#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CODE_DIR="$ROOT_DIR/code"
MODE="${1:-all}"
OUT_DIR="${2:-}"
if [ "$MODE" = "c99-out" ]; then
    if [ -z "$OUT_DIR" ]; then
        echo "usage: $0 c99-out <out_dir>" >&2
        exit 2
    fi
    BUILD_DIR="$OUT_DIR/.build_replay"
    mkdir -p "$OUT_DIR" "$BUILD_DIR"
else
    RES_DIR="$ROOT_DIR/results"
    BUILD_DIR="$CODE_DIR/.build_replay"
    mkdir -p "$RES_DIR" "$BUILD_DIR"
fi
PYTHON_BIN="${PYTHON_BIN:-python3}"

trap 'rm -rf "$BUILD_DIR"' EXIT

CFLAGS="-std=c99 -Wall -Wextra -Werror -pedantic -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin"
CC_BIN="${CC:-gcc}"

echo "=== 1. Compiling C99 Certifier (-O0, -O2, UBSan/ASan) ==="
SAN_FLAGS="-fsanitize=undefined,address"
SAN_LABEL="UBSan+ASan"
if [ "$(ulimit -v)" != "unlimited" ]; then
    SAN_FLAGS="-fsanitize=undefined -fno-sanitize-recover=all"
    SAN_LABEL="UBSan"
fi
"$CC_BIN" $CFLAGS -O0 "$CODE_DIR/certify_hatano_nelson.c" -o "$BUILD_DIR/cert_O0"
"$CC_BIN" $CFLAGS -O2 "$CODE_DIR/certify_hatano_nelson.c" -o "$BUILD_DIR/cert_O2"
"$CC_BIN" $CFLAGS -O1 $SAN_FLAGS "$CODE_DIR/certify_hatano_nelson.c" -o "$BUILD_DIR/cert_ubsan"

echo "=== 2. Disassembly FMA=0 Audit ==="
FMA_HITS_O0="$(objdump -d "$BUILD_DIR/cert_O0" | awk '/(^|[[:space:]])v?fn?m(add|sub)/')"
FMA_HITS_O2="$(objdump -d "$BUILD_DIR/cert_O2" | awk '/(^|[[:space:]])v?fn?m(add|sub)/')"
if [ -n "$FMA_HITS_O0" ] || [ -n "$FMA_HITS_O2" ]; then
    echo "FAIL: FMA instruction detected in disassembly" >&2
    exit 1
fi
echo "FMA=0 verified on both -O0 and -O2 binaries."

echo "=== 3. Running Certified Suite & Comparing -O0 == -O2 == UBSan ==="
"$BUILD_DIR/cert_O0" > "$BUILD_DIR/out_O0.txt"
"$BUILD_DIR/cert_O2" > "$BUILD_DIR/out_O2.txt"
"$BUILD_DIR/cert_ubsan" > "$BUILD_DIR/out_ubsan.txt"

SHA_O0="$(sha256sum "$BUILD_DIR/out_O0.txt" | awk '{print $1}')"
SHA_O2="$(sha256sum "$BUILD_DIR/out_O2.txt" | awk '{print $1}')"
SHA_UB="$(sha256sum "$BUILD_DIR/out_ubsan.txt" | awk '{print $1}')"

if [ "$SHA_O0" != "$SHA_O2" ] || [ "$SHA_O0" != "$SHA_UB" ]; then
    echo "FAIL: C99 output mismatch (-O0 vs -O2 vs UBSan)" >&2
    exit 1
fi

echo "=== 4. Running Paired Control & Sabotage --selftest ==="
"$BUILD_DIR/cert_O0" --selftest > "$BUILD_DIR/selftest_O0.txt"
"$BUILD_DIR/cert_O2" --selftest > "$BUILD_DIR/selftest_O2.txt"
"$BUILD_DIR/cert_ubsan" --selftest > "$BUILD_DIR/selftest_ubsan.txt"
diff -u "$BUILD_DIR/selftest_O0.txt" "$BUILD_DIR/selftest_O2.txt"
diff -u "$BUILD_DIR/selftest_O0.txt" "$BUILD_DIR/selftest_ubsan.txt"

if [ "$MODE" = "c99-out" ]; then
    cp "$BUILD_DIR/out_O0.txt" "$OUT_DIR/certify_c99.txt"
    cp "$BUILD_DIR/selftest_O0.txt" "$OUT_DIR/certify_selftest.txt"
    exit 0
fi

cp "$BUILD_DIR/out_O0.txt" "$RES_DIR/certify_c99.txt"
cat "$BUILD_DIR/selftest_O0.txt" > "$RES_DIR/certify_selftest.txt"
cat > "$CODE_DIR/cert_audit.txt" <<EOF
C99 Certifier Build & Parity Audit
Compiler: $("$CC_BIN" --version | head -n 1)
Flags: $CFLAGS
FMA=0
-O0 == -O2 (byte-identical SHA-256: $SHA_O0)
-O0 == $SAN_LABEL (byte-identical SHA-256: $SHA_UB)
Selftest (-O0 == -O2 == $SAN_LABEL): $(grep 'SELFTEST SUMMARY' "$BUILD_DIR/selftest_O0.txt")
EOF
cat "$CODE_DIR/cert_audit.txt"

echo "=== 5. Running Python Verification & Boundary Scan ==="
"$PYTHON_BIN" -I "$CODE_DIR/verify.py" > "$RES_DIR/verify.txt"
"$PYTHON_BIN" -I "$CODE_DIR/boundary_scan.py" > "$RES_DIR/boundary_scan.txt"
cat "$RES_DIR/verify.txt"
cat "$RES_DIR/boundary_scan.txt"

echo "REPLAY OK: ALL CHECKS PASSED"
