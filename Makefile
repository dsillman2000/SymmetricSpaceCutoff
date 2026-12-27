.DEFAULT_GOAL := all
.PHONY: all build clean check

all: build

help:
	@echo "Targets:"
	@echo "  build       build the SymmetricSpaceCutoff library (lake build)"
	@echo "  check       alias for build"
	@echo "  clean       lake clean"

build:
	lake build

check: build

clean:
	lake clean
