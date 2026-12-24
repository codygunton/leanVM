module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampEdge
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Div

/-!
# `step_sums`' sums trampoline: a task's start (x86-64)

The claim's tasks `t` from `start` to `stop`; task `t`'s chunk is `512` entries from
`buf + 48 · 512 t` (`chunkA`), `8` blocks of `64`.

- `L21`, `L40`, `L41`, `L15`, `L192`: the ghosts and the buffer (`SumsLayout.BufAt`) at a task's
  start, at `divl`, after the division, at the next task, at the epilogue;
- `edgeE`: from the entry to the first task (the claim is not empty);
- `edge15`: the next task or the epilogue;
- `edge21`: the chunk's width is `512`: to `divl` (`n < 2 ^ 32`) or `divq`; the division by zero
  is dead;
- `div34`, `div40`, `edge35`: the division, `n / 512` and `0`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' eval_add eval_sub eval_mul
  eval_var eval_lit cond_ult cond_eq cond_not toNat_ofNat_lt ofNat_inj)

@[expose] public section

variable [Kraken.Labels]

/-- Task `t`, between the claim's start and stop, in ghost `50`. -/
def LT (x : Cx) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  x.c.start ≤ t ∧ t < x.c.stop ∧ g 50 = BitVec.ofNat 64 t

/-- **At task `t`'s start**: the buffer as the tasks before it left it. -/
def L21 (x : Cx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LT x t g ∧ x.y.BufAt x.m0.dmem x.c.start t 0 0 d.dmem

/-- At `divl`: `n` below `2 ^ 32`. -/
def L40 (x : Cx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  L21 x t g d ∧ x.y.n < 2 ^ 32

/-- After the division: the quotient and the remainder of `n` by the width. -/
def L41 (x : Cx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  L21 x t g d ∧ g 60 = BitVec.ofNat 64 (x.y.n / x.y.w) ∧ g 61 = BitVec.ofNat 64 (x.y.n % x.y.w)

/-- **At the next task** (`.LBB226_26`): task `t` done. -/
def L15 (x : Cx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LT x t g ∧ x.y.BufAt x.m0.dmem x.c.start (t + 1) 0 0 d.dmem

/-- **At the epilogue**: every task of the claim done. -/
def L192 (x : Cx) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.y.BufAt x.m0.dmem x.c.start x.c.stop 0 0 d.dmem

/-- At the entry: the entry's memory. -/
def LE (x : Cx) (_g : Nat → BitVec 64) (d : MachineData) : Prop := d.dmem = x.m0.dmem

end

/-! ## The numbers -/

public section

variable [Kraken.Labels] {x : Cx}

namespace Cx

variable (hx : x.Ok)
include hx

theorem n_lt : x.y.n < 2 ^ 64 := by
  have h := hx.mem.np
  rw [← h.2]; exact VTramp.wordOf_lt_pow _ _ 8

theorem w_eq : x.y.w = 512 := x.y.w_eq hx.mem.nLog9 hx.mem.n_pos

theorem tasks_eq : x.y.tasks = x.y.n / 512 := x.y.tasks_eq hx.mem.nLog9 hx.mem.n_pos

theorem n_mod : x.y.n % 512 = 0 := by
  obtain ⟨q, hq⟩ := x.y.dvd512 hx.mem.nLog9
  rw [hq, Nat.mul_mod_right]

theorem stop_le : x.c.stop ≤ x.y.n / 512 := by rw [← tasks_eq hx]; exact hx.claim.2.1

theorem start_lt : x.c.start < x.c.stop := hx.claim.1

theorem stop_lt : x.c.stop < 2 ^ 64 := hx.rdx ▸ (reg x.m0 .rdx).isLt

theorem buf_nw : x.y.buf.toNat + 48 * x.y.n ≤ 2 ^ 64 := hx.mem.buf.2

theorem g_start {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) : g 4 = BitVec.ofNat 64 x.c.start := by
  rw [show g 4 = reg x.m0 .rsi from hf.regs .rsi, ← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem g_stop {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) : g 3 = BitVec.ofNat 64 x.c.stop := by
  rw [show g 3 = reg x.m0 .rdx from hf.regs .rdx, ← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The buffer is data memory at the entry. -/
theorem buf_mapped : Mapped x.m0.dmem x.y.buf (48 * x.y.n) := fun i hi ↦
  hx.kept0 _ (by rw [hx.mem.buf.1 i (by simpa using hi)]; rfl)

end Cx

end

/-! ## The entry and the next task -/

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- The claim's entry state is at the entry cut with `LE`. -/
theorem at_entryE : At2 k x.m0 fsz x.Out x.BufH entry (PL x (LE x)) x.gE ⟨x.m0, Host.addrOf k⟩ :=
  at_entry hx ⟨⟨vG_gE, hx.df, ⟨⟨x.σ, hx.rtAt, hx.tls, by simp, fun _ h ↦ .inl h, by simp⟩,
    HoleKept.refl _⟩⟩, rfl⟩

/-- **From the entry to the first task.** -/
theorem edgeE (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH entry (PL x (LE x)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c21 (PL x (L21 x x.c.start)) g' st') st := by
  have hs := g_start hx hA.fixed
  have ht := g_stop hx hA.fixed
  have hlt := start_lt hx
  have hsl := stop_lt hx
  have hult : (SBool.cmp .ult .W64 (.var 4) (.var 3)).eval (entry.envAt k g st.data) = true := by
    rw [cond_ult, eval_var, eval_var]
    show decide ((g 4).toNat < (g 3).toNat) = true
    rw [hs, ht, toNat_ofNat_lt (by omega), toNat_ofNat_lt hsl]
    exact decide_eq_true hlt
  refine At2.walk hp hA wE ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (by simp only [cond_not, hult]; decide),
      fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, next0 hx hA rfl hm hpc ok_wE.1
        (fun q hq ↦ by simp only [limE, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩)
        ok_wE.2 (by decide) (by decide) rfl rfl fun hbuf ↦ ⟨⟨le_rfl, hlt, ?_⟩, ?_⟩⟩, trivial⟩
  · rw [gOf_given' (rfl : σE.lookup 50 = _), eval_var]; exact hs
  · have h0 : st.data.dmem = x.m0.dmem := hA.p.2
    exact bufAt_congr (x.y.bufAt_start (buf_mapped hx) x.c.start) fun p hp ↦ by
      rw [hbuf p hp, h0]

/-- **The next task, or the epilogue.** -/
theorem edge15 (hp : Placed code k) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c21 (PL x (L21 x (t + 1))) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c192 (PL x (L192 x)) g' st') st := by
  obtain ⟨-, ⟨hst, htl, h50⟩, hbuf⟩ := hA.p
  have ht := g_stop hx hA.fixed
  have hsl := stop_lt hx
  have hlast : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3)).eval
      (c15.envAt k g st.data) = decide (t + 1 = x.c.stop) := by
    rw [cond_eq, eval_add, eval_var, eval_lit, eval_var]
    change (g 50 + _ == g 3) = _
    rw [h50, ht, ← BitVec.ofNat_add]
    by_cases h : t + 1 = x.c.stop
    · rw [h]; simp
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (ofNat_inj (by omega) hsl he)
  have hlim : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ fsz + 8 := fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩
  refine At2.walk hp hA w15 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, .inr (next0 hx hA rfl hm hpc ok_w15_end.1 hlim
        ok_w15_end.2 (by decide) (by decide) rfl rfl fun hb ↦ ?_)⟩,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, .inl (next0 hx hA rfl hm hpc ok_w15.1 hlim
        ok_w15.2 (by decide) (by decide) rfl rfl fun hb ↦ ⟨⟨by omega, ?_, ?_⟩, ?_⟩)⟩, trivial⟩
  · have hl : t + 1 = x.c.stop := by simpa only [hlast, decide_eq_true_eq] using hc.1
    show x.y.BufAt x.m0.dmem x.c.start x.c.stop 0 0 st'.data.dmem
    rw [← hl]
    exact bufAt_congr hbuf hb
  · have hl : ¬ t + 1 = x.c.stop := by simpa only [hlast, decide_eq_false_iff_not] using hc.1
    omega
  · rw [gOf_given' (rfl : σNextT.lookup 50 = _), eval_add, eval_var, eval_lit]
    change g 50 + _ = _
    rw [h50, ← BitVec.ofNat_add]
  · exact bufAt_congr hbuf hb

/-! ## The division -/

omit hx in
/-- `n` and the width at a task's start: `n` in ghost `32`, the width `512` in ghost `31`. -/
theorem g_n {g : Nat → BitVec 64} (hv : VG x g) : g 32 = BitVec.ofNat 64 x.y.n :=
  hv 32 (by decide) (by decide) (by decide)

theorem g_w {g : Nat → BitVec 64} (hv : VG x g) : g 31 = 512#64 := by
  rw [hv 31 (by decide) (by decide) (by decide)]
  show BitVec.ofNat 64 x.y.w = _
  rw [w_eq hx]

omit [Host] hx in
/-- `(n | 512) >> 32 = 0`: `n < 2 ^ 32`. -/
theorem lt32 {n : Nat} (hn : n < 2 ^ 64)
    (h : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n) 512#64)
      (BitVec.ofNat 64 32) = BitVec.ofNat 64 0) : n < 2 ^ 32 := by
  simp only [BinOp.apply] at h
  change (BitVec.ofNat 64 n ||| 512#64) >>> 32 = 0#64 at h
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h'
  have h1 : n ≤ n ||| (512#64).toNat := Nat.left_le_or
  rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_zero, Nat.div_eq_zero_iff_lt (by decide)] at h'
  omega

/-- **A task's start**: to `divl` (`n < 2 ^ 32`) or `divq`; the width is not zero. -/
theorem edge21 (hp : Placed code k) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c21 (PL x (L21 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c40 (PL x (L40 x t)) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c34 (PL x (L21 x t)) g' st') st := by
  obtain ⟨⟨hv, -, -⟩, hL⟩ := hA.p
  have hn := g_n hv
  have hw := g_w hx hv
  have hnl := n_lt hx
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)).eval
      (c21.envAt k g st.data) = false := by
    rw [cond_eq]
    change (BinOp.apply .and .W64 (g 31) (g 31) == BitVec.ofNat 64 0) = false
    rw [hw]; decide
  have hlim : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ fsz + 8 := fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩
  refine At2.walk hp hA w21 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ by have h := hc.1; simp only [hz, Bool.false_eq_true] at h,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, .inl (next0 hx hA rfl hm hpc ok_w21_32.1 hlim
        ok_w21_32.2 (by decide) (by decide) rfl rfl fun hb ↦
          ⟨⟨hL.1, bufAt_congr hL.2 hb⟩, lt32 hnl (by
            have h := hc.1
            simp only [cond_eq] at h
            change (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 32) (g 31)) (BitVec.ofNat 64 32) ==
              BitVec.ofNat 64 0) = true at h
            rw [hn, hw] at h
            exact beq_iff_eq.mp h)⟩)⟩,
      fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, .inr (next0 hx hA rfl hm hpc ok_w21_64.1 hlim
        ok_w21_64.2 (by decide) (by decide) rfl rfl fun hb ↦ ⟨hL.1, bufAt_congr hL.2 hb⟩)⟩,
      trivial⟩

/-- The quotient and the remainder of `n` by `512`, as `L41` has them. -/
theorem quot_ghosts : x.y.n / x.y.w = x.y.n / 512 ∧ x.y.n % x.y.w = 0 := by
  rw [w_eq hx]; exact ⟨rfl, n_mod hx⟩

/-- **`divq`** (`c34`): RAX the quotient `n / 512`, RDX `0`, at `c35`. -/
theorem div34 (hp : Placed code k) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c34 (PL x (L21 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c35 (PL x (L41 x t)) g' st') st := by
  obtain ⟨⟨hv, hdf, hrt⟩, hL⟩ := hA.p
  have hnl := n_lt hx
  have hn := g_n hv
  have hw := g_w hx hv
  obtain ⟨e1, e2, f60, f61⟩ := ok_div34
  -- Ghosts `60` and `61`: the quotient and the remainder.
  let q : BitVec 64 := BitVec.ofNat 64 (x.y.n / x.y.w)
  let r : BitVec 64 := BitVec.ofNat 64 (x.y.n % x.y.w)
  let g' := setG (setG g 60 q) 61 r
  have hrs : ∀ j, j = 60 ∨ j = 61 → ∀ p ∈ c34.rs, p.1 ≠ j := by
    intro j hj p hp; rcases hj with rfl | rfl <;> (revert p; decide)
  have hA1 : At2 k x.m0 fsz x.Out x.BufH c34 (PL x (L21 x t)) (setG g 60 q) st :=
    hA.update (by decide) (hrs 60 (.inl rfl)) f60 (fun _ ↦ Iff.rfl)
      ⟨⟨fun j h1 h2 h3 ↦ (setG_ne (by omega)).trans (hv j h1 h2 h3), hdf, hrt⟩,
        ⟨⟨hL.1.1, hL.1.2.1, (setG_ne (by decide)).trans hL.1.2.2⟩, hL.2⟩⟩
  have hA2 : At2 k x.m0 fsz x.Out x.BufH c34 (PL x (L21 x t)) g' st :=
    hA1.update (by decide) (hrs 61 (.inr rfl)) f61 (fun _ ↦ Iff.rfl)
      ⟨⟨fun j h1 h2 h3 ↦ (setG_ne (by omega)).trans (hA1.p.1.1 j h1 h2 h3), hdf, hrt⟩,
        ⟨⟨hL.1.1, hL.1.2.1, (setG_ne (by decide)).trans hA1.p.2.1.2.2⟩, hL.2⟩⟩
  have hax : st.data.regs.get64 .rax = BitVec.ofNat 64 x.y.n :=
    (hA2.m.regs .rax _ rfl).trans (by
      show setG (setG g 60 q) 61 r 32 = _
      rw [setG_ne (by decide), setG_ne (by decide)]; exact hn)
  have hdi : st.data.regs.get64 .rdi = 512#64 :=
    (hA2.m.regs .rdi _ rfl).trans (by
      show setG (setG g 60 q) 61 r 31 = _
      rw [setG_ne (by decide), setG_ne (by decide)]; exact hw)
  have hdx : st.data.regs.get64 .rdx = 0#64 := hA2.m.regs .rdx _ rfl
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 34) := hA.pc
  subst hpc
  have hnn : (BitVec.ofNat 64 x.y.n).toNat = x.y.n := toNat_ofNat_lt hnl
  refine Eventually.bind (step_div (.inr rfl) (i := 60) (j := 61) (placed_infix hp (i := 34) rfl)
    hA2.m (by rw [hdx]; rfl) (by rw [hdi]; decide) ?_ ?_) fun s ⟨hps, hms⟩ ↦ .done _ ⟨gOf [] (c34.envAt k g' d), ?_⟩
  · show setG (setG g 60 q) 61 r 60 = _
    rw [setG_ne (by decide), setG_eq, hax, hdi, udivW, low_W64, low_W64, hnn]
    show BitVec.ofNat 64 (x.y.n / x.y.w) = _
    rw [w_eq hx]; rfl
  · show setG (setG g 60 q) 61 r 61 = _
    rw [setG_eq, hax, hdi, umodW, low_W64, low_W64, hnn]
    show BitVec.ofNat 64 (x.y.n % x.y.w) = _
    rw [w_eq hx]; rfl
  · have hn' := hA2.nextF (B := c35) (H' := x.BufH) (P' := PL x (L41 x t)) hms
      (by rw [hps, Nat.add_assoc]; rfl) e1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) (covered_cov (fun _ _ ↦ rfl) e2 fun a h ↦ h) ?_
    · exact hn'
    · have hds : s.data.dmem = d.dmem := hms.dmem_eq_ro hA2.wf rfl
      refine ⟨⟨hA2.p.1.1, ?_, ?_⟩, ⟨hA2.p.2.1, bufAt_congr hL.2 fun p _ ↦ by rw [hds]⟩,
        by show setG (setG g 60 q) 61 r 60 = q; exact (setG_ne (by decide)).trans setG_eq,
        by show setG (setG g 60 q) 61 r 61 = r; exact setG_eq⟩
      · exact hms.df.trans hdf
      · exact ⟨by rw [hds]; exact hrt.1, fun p hp hn ↦ by rw [hds]; exact hrt.2 p hp hn⟩

/-- **`divl`** (`c40`, `n < 2 ^ 32`): RAX the quotient `n / 512`, RDX `0`, at `c41`. -/
theorem div40 (hp : Placed code k) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c40 (PL x (L40 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c41 (PL x (L41 x t)) g' st') st := by
  obtain ⟨⟨hv, hdf, hrt⟩, hL, h32⟩ := hA.p
  have hnl := n_lt hx
  have hn := g_n hv
  have hw := g_w hx hv
  obtain ⟨e1, e2, f60, f61⟩ := ok_div40
  let q : BitVec 64 := BitVec.ofNat 64 (x.y.n / x.y.w)
  let r : BitVec 64 := BitVec.ofNat 64 (x.y.n % x.y.w)
  let g' := setG (setG g 60 q) 61 r
  have hrs : ∀ j, j = 60 ∨ j = 61 → ∀ p ∈ c40.rs, p.1 ≠ j := by
    intro j hj p hp; rcases hj with rfl | rfl <;> (revert p; decide)
  have hA1 : At2 k x.m0 fsz x.Out x.BufH c40 (PL x (L40 x t)) (setG g 60 q) st :=
    hA.update (by decide) (hrs 60 (.inl rfl)) f60 (fun _ ↦ Iff.rfl)
      ⟨⟨fun j h1 h2 h3 ↦ (setG_ne (by omega)).trans (hv j h1 h2 h3), hdf, hrt⟩,
        ⟨⟨hL.1.1, hL.1.2.1, (setG_ne (by decide)).trans hL.1.2.2⟩, hL.2⟩, h32⟩
  have hA2 : At2 k x.m0 fsz x.Out x.BufH c40 (PL x (L40 x t)) g' st :=
    hA1.update (by decide) (hrs 61 (.inr rfl)) f61 (fun _ ↦ Iff.rfl)
      ⟨⟨fun j h1 h2 h3 ↦ (setG_ne (by omega)).trans (hA1.p.1.1 j h1 h2 h3), hdf, hrt⟩,
        ⟨⟨hL.1.1, hL.1.2.1, (setG_ne (by decide)).trans hA1.p.2.1.1.2.2⟩, hL.2⟩, h32⟩
  have hax : (low .W32 (st.data.regs.get64 .rax)).toNat = x.y.n := by
    rw [hA2.m.regs .rax _ rfl]
    show (low .W32 (UnOp.apply .trunc .W32 (setG (setG g 60 q) 61 r 32))).toNat = _
    rw [setG_ne (by decide), setG_ne (by decide), hn]
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hdi : (low .W32 (st.data.regs.get64 .rdi)).toNat = 512 := by
    rw [hA2.m.regs .rdi _ rfl]
    show (low .W32 (setG (setG g 60 q) 61 r 31)).toNat = _
    rw [setG_ne (by decide), setG_ne (by decide), hw]
    rfl
  have hdx : st.data.regs.get64 .rdx = 0#64 := hA2.m.regs .rdx _ rfl
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 40) := hA.pc
  subst hpc
  refine Eventually.bind (step_div (.inl rfl) (i := 60) (j := 61) (placed_infix hp (i := 40) rfl)
    hA2.m (by rw [hdx]; rfl) (fun h ↦ by rw [h] at hdi; simp at hdi) ?_ ?_)
    fun s ⟨hps, hms⟩ ↦ .done _ ⟨gOf [] (c40.envAt k g' d), ?_⟩
  · show setG (setG g 60 q) 61 r 60 = _
    rw [setG_ne (by decide), setG_eq, udivW, hax, hdi]
    show BitVec.ofNat 64 (x.y.n / x.y.w) = _
    rw [w_eq hx]
  · show setG (setG g 60 q) 61 r 61 = _
    rw [setG_eq, umodW, hax, hdi]
    show BitVec.ofNat 64 (x.y.n % x.y.w) = _
    rw [w_eq hx]
  · have hn' := hA2.nextF (B := c41) (H' := x.BufH) (P' := PL x (L41 x t)) hms
      (by rw [hps, Nat.add_assoc]; rfl) e1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) (covered_cov (fun _ _ ↦ rfl) e2 fun a h ↦ h) ?_
    · exact hn'
    · have hds : s.data.dmem = d.dmem := hms.dmem_eq_ro hA2.wf rfl
      refine ⟨⟨hA2.p.1.1, ?_, ?_⟩, ⟨hA2.p.2.1.1, bufAt_congr hL.2 fun p _ ↦ by rw [hds]⟩,
        by show setG (setG g 60 q) 61 r 60 = q; exact (setG_ne (by decide)).trans setG_eq,
        by show setG (setG g 60 q) 61 r 61 = r; exact setG_eq⟩
      · exact hms.df.trans hdf
      · exact ⟨by rw [hds]; exact hrt.1, fun p hp hn ↦ by rw [hds]; exact hrt.2 p hp hn⟩

/-- **After `divq`** (`c35`): the jump to `c41`. -/
theorem edge35 (hp : Placed code k) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c35 (PL x (L41 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c41 (PL x (L41 x t)) g' st') st := by
  obtain ⟨-, hL, h60, h61⟩ := hA.p
  refine At2.walk hp hA w35 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, next0 hx hA rfl hm hpc ok_w35.1
      (fun q hq ↦ by simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩)
      ok_w35.2 (by decide) (by decide) rfl rfl fun hb ↦
        ⟨⟨hL.1, bufAt_congr hL.2 hb⟩, h60, h61⟩⟩, trivial⟩

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
