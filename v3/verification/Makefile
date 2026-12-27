CC = gcc
CFLAGS = -O3 -march=native -ffp-contract=off -fno-math-errno -fopenmp -Wall -Wextra -std=c11
LDLIBS = -lmpfr -lgmp -lm
BIN = build
OUT = rerun
FAST = check_input check_subsqrt check_steps check_five verify_cover carry_wiener check_kernel
LARGE = cert_disc certify_phi_zero pair condition abs_moment spline digit_cert mu_corr phi_corr check_last_cone weighted_all weighted_zero weighted_one weighted_fine
OMP_NUM_THREADS ?= 20
export OMP_NUM_THREADS
.PHONY: all quick programs
all: quick
programs: $(addprefix $(BIN)/,$(LARGE) $(FAST)) $(BIN)/check_results
$(BIN) $(OUT):
	mkdir -p $@
$(BIN)/pair $(BIN)/check_last_cone: CFLAGS += -mavx512f -mfma -mprefer-vector-width=512
$(BIN)/cert_disc: CFLAGS += -DANG=25600 -DGRID=1600 -DK=20
$(BIN)/condition $(BIN)/phi_corr: CFLAGS += -DGRID=60
$(BIN)/%: %.c | $(BIN)
	$(CC) $(CFLAGS) $< $(LDLIBS) -o $@
$(BIN)/check_steps $(BIN)/check_five: check_subsqrt.c
$(BIN)/abs_moment $(BIN)/digit_cert $(BIN)/spline $(BIN)/mu_corr: certify_sparse.c
$(BIN)/mu_corr: spline.c
$(BIN)/phi_corr: condition.c
quick: $(BIN)/check_results $(addprefix $(BIN)/,$(FAST)) | $(OUT)
	@set -e; for f in $(FAST); do \
		$(BIN)/$$f > $(OUT)/$$f.out; \
		diff -u results/$$f.out $(OUT)/$$f.out; \
		echo "$$f passed"; \
	done
	@$(BIN)/check_results results moments
	@$(BIN)/check_results results slopes
$(addprefix $(BIN)/,weighted_all weighted_one weighted_zero weighted_fine): sixth_root.h
.PHONY: moments slopes
moments: programs
	bash reproduce.sh moments
slopes: programs
	bash reproduce.sh slopes
