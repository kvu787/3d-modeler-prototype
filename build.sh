#!/bin/sh
# Compiles subd.c and embeds it in subd-wasm.js, because the page loads it as text. Needs clang with the wasm32 target and wasm-ld.
set -e
cd "$(dirname "$0")"
clang --target=wasm32 -O3 -msimd128 -mbulk-memory -nostdlib -Wl,--no-entry -Wl,--strip-all -o /tmp/subd.wasm subd.c
printf '// Built from subd.c by build.sh. Do not edit.\nconst SUBD_WASM = "%s";\nif (typeof module !== "undefined") module.exports = SUBD_WASM;\n' "$(base64 -w0 /tmp/subd.wasm)" > subd-wasm.js
