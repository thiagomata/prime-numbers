FROM ubuntu:26.04

ARG TARGETARCH
ARG LEAN_VERSION=4.19.0

RUN apt-get update && apt-get install -y --no-install-recommends \
    build-essential ca-certificates curl git libarchive-tools python3 zstd && \
    ln -s /usr/bin/bsdtar /usr/local/bin/tar

ENV PATH="/opt/lean/bin:${PATH}" \
    MATHLIB_CACHE_DIR="/var/cache/mathlib"

WORKDIR /work
COPY lean-toolchain lakefile.toml lake-manifest.json ./

RUN test "$(cat lean-toolchain)" = "leanprover/lean4:v${LEAN_VERSION}" && \
    case "${TARGETARCH}" in \
      amd64) lean_platform=linux ;; \
      arm64) lean_platform=linux_aarch64 ;; \
      *) echo "Unsupported Lean platform: ${TARGETARCH}" >&2; exit 1 ;; \
    esac && \
    curl --fail --location --silent --show-error --retry 3 \
      "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-${lean_platform}.tar.zst" \
      --output /tmp/lean.tar.zst && \
    mkdir -p /opt/lean && \
    tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 && \
    lean --version

COPY docker/bootstrap-dependencies.py /usr/local/bin/bootstrap-lean-dependencies.py
RUN python3 /usr/local/bin/bootstrap-lean-dependencies.py && \
    lake exe cache get \
      Mathlib.Data.ZMod.Basic \
      Mathlib.Data.Finset.Card \
      Mathlib.Order.Interval.Finset.Nat \
      Mathlib.Algebra.Order.BigOperators.Group.Finset \
      Mathlib.Data.List.Sort

COPY PrimeNumbers.lean ./
COPY PrimeNumbers ./PrimeNumbers
COPY --chmod=0755 docker/check.sh /usr/local/bin/check-lean

ENTRYPOINT ["check-lean"]
