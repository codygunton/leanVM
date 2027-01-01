module

public import ProverAsm.Witness.X64.BlockLanes.StepsEntry
public import Elf.X64.Sym.Div
public import ProverAsm.Runtime.X64.Reach
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: the allocations

- `c10_step`: `depth` is neither `0` (the division's panic) nor above `24`: to `c19`;
- `c19_step`: `24 / depth` (`step_div`, ghosts `25`, `26`), then `malloc` of the buffer (`c36`);
- `c36_step`: a failed `malloc` ends in a stop entry, else `.LBB207_5` (`c39`);
- `c39_step`, `c49_step`: `calloc` of the state, then of `u`; a failure ends in a stop entry;
- `c56_step`: to the slice (`c62`), the state and `u` zeros.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The frame's region. -/
abbrev L6' : List (Nat × Nat × Nat) := [(6, 0, 1256)]

theorem code_19 : ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code[19]? = some (divDir .W32 .r12) :=
    by decide +kernel

section
variable [Host] {k : Nat} {x : Ctx}

/-- `depth`, ghost `4`. -/
theorem g4_depth {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hx : Ok x) (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) : g 4 = BitVec.ofNat 64 x.depth := by
  rw [g4_of hA, ← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A register tested against zero (`testq %r, %r; je`), the branch taken. -/
theorem eq_of_test {env : Env} {v : BitVec 64} {j : Nat} (hv : env.vars j = v)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = true) :
    v = 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
    BitVec.setWidth_eq, BitVec.and_self, hv, beq_iff_eq] at h
  exact h

/-- `depth` is not `0`. -/
theorem depth_ne (hx : Ok x) : BitVec.ofNat 64 x.depth ≠ 0 := by
  have := hx.depthPos
  have := hx.depth_le
  intro h
  have := congrArg BitVec.toNat h
  simp at this
  omega

/-- `depth` is not above `24` (`cmpq $24, %r; ja`). -/
theorem not_gt24 (hx : Ok x) {env : Env} {j : Nat} (hv : env.vars j = BitVec.ofNat 64 x.depth) :
    ((SBool.cmp .ult .W64 (.var j) (.lit 24)).not.and (SBool.cmp .eq .W64 (.var j) (.lit 24)).not).eval
      env = false := by
  have := hx.depthPos
  have := hx.depth_le
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, hv]
  rcases Nat.lt_or_ge x.depth 24 with h | h
  · have : (BitVec.ofNat 64 x.depth).ult (BitVec.ofNat 64 24) = true := by
      simp [BitVec.ult]; omega
    simp [this]
  · have : x.depth = 24 := by omega
    simp [this]

/-- `depth` is at most `24` (`cmpq $24, %r; jbe`). -/
theorem le24 (hx : Ok x) {env : Env} {j : Nat} (hv : env.vars j = BitVec.ofNat 64 x.depth) :
    ((SBool.cmp .ult .W64 (.var j) (.lit 24)).or (SBool.cmp .eq .W64 (.var j) (.lit 24))).eval
      env = true := by
  have := hx.depthPos
  have := hx.depth_le
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, hv]
  rcases Nat.lt_or_ge x.depth 24 with h | h
  · have : (BitVec.ofNat 64 x.depth).ult (BitVec.ofNat 64 24) = true := by
      simp [BitVec.ult]; omega
    simp [this]
  · have : x.depth = 24 := by omega
    simp [this]

/-- **From `c10`**: `depth` is neither `0` nor above `24`, so the walk reaches `c19`. -/
theorem c10_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c10 x.tag) (P10 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c19 x.tag) (P10 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨hB, hrt, hdf⟩ := hA.p
  have h4 := g4_depth hx hA
  have hd0 := hx.depthPos
  have hd24 := hx.depth_le
  obtain ⟨S0, S1, S2, hw, chk_10⟩ := walk_10 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (eq_of_test (v := g 4) rfl hc.1) (by rw [h4]; exact depth_ne hx)
  · have h : SBool.eval ((c10 x.tag).envAt k g st.data) _ = true := hc.1
    rw [not_gt24 hx h4] at h
    exact absurd h (by decide)
  · have hW := hm.sameOutside_within hA.wf (lim := L6') chk_10.1
    exact .done _ ⟨_, hA.next hm hpc (B := c19 x.tag) (σ := []) (p := 7) (lim := L6') chk_10.2
      (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl hB.2.2.2.2.2.2)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
      ⟨hB, rtNow_leaf hx rfl hB.2.2.2.2.2.2 hA hm hW hrt, hm.df.trans hdf⟩⟩

/-- The ghosts at `c19` with the quotient and the remainder of `24` by `depth`. -/
def g19 (x : Ctx) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 25 then BitVec.ofNat 64 x.q else if j = 26 then BitVec.ofNat 64 (24 % x.depth) else g j

omit [Host] in
theorem g19_of {g : Nat → BitVec 64} : ∀ j, j ∉ [25, 26] → g19 x g j = g j := fun j hj ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp [g19, hj.1, hj.2]

omit [Host] in
theorem c19_words : ∀ t, (c19 t).words.all (avoids [25, 26] ·.v) = true := by decide

omit [Host] in
theorem labs_lookup : ∀ p ∈ labs, labs.lookup p.1 = some p.2 := by decide

/-- **The quotient's ghosts at `c19`**: `c19`'s facts read neither `25` nor `26`. -/
theorem c19_reghost {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c19 x.tag) (P10 x) g st (rtRel x.σ0.own)) :
    At2 k x.m0 48 x.Out (Hs x) (c19 x.tag) (P10 x) (g19 x g) st (rtRel x.σ0.own) := by
  obtain ⟨hB, hrt, hdf⟩ := hA.p
  refine At2.reghost hA (J := [25, 26]) g19_of (by decide) rfl (fun p hp ↦ ?_) (c19_words _)
    rfl rfl rfl labs_lookup (fun _ h ↦ h)
    ⟨hB.congr fun j hj ↦ g19_of j (by simp at hj ⊢; omega), hrt, hdf⟩
  simp only [c19, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

omit [Host] in
/-- The quotient, as the code truncates it to 32 bits. -/
theorem trunc_q :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.q) = BitVec.ofNat 64 x.q := by
  have := q_le x
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

omit [Host] in
/-- The buffer's bytes, as `malloc`'s argument. -/
theorem mul_q :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 x.q) (BitVec.ofNat 64 102400) =
      BitVec.ofNat 64 (8 * x.len) := by
  have := q_le x
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Ctx.len]
  omega

/-- **From `c19`, the call kept**: `24 / depth`, then `malloc` of the buffer, which returns at `c36` with RAX its
answer (ghost 22). -/
theorem c19_stepR (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA0 : At2 k x.m0 48 x.Out (Hs x) (c19 x.tag) (P10 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c36 x.tag) (P36 x) g' st' (rtRel x.σ0.own) ∧
        CallAnswered "malloc" st st' (g' 22)) st := by
  have hA := c19_reghost hA0
  obtain ⟨hB, hrt, hdf⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  have h4 : g19 x g 4 = BitVec.ofNat 64 x.depth := g4_depth hx hA
  have hd0 := hx.depthPos
  have hd24 := hx.depth_le
  let env := (c19 x.tag).envAt k (g19 x g) st.data
  have hrax : st.data.regs.get64 .rax = 24#64 := hA.m.regs .rax (.lit 24) rfl
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 x.depth := (hA.m.regs .r12 (.var 4) rfl).trans h4
  have hlow : (low .W32 (BitVec.ofNat 64 x.depth)).toNat = x.depth := by
    rw [low_toNat']; simp only [BitVec.toNat_ofNat, Width.bits]; omega
  obtain ⟨d0, pc0⟩ := st
  have hpc0 : pc0 = Host.addrOf (k + 19) := hA.pc
  subst hpc0
  refine Eventually.bind (eventually_reaches (step_div (Or.inl rfl) (r := .r12) (i := 25) (j := 26)
    (infix_one hp.1 code_19) hA.m ?_ ?_ ?_ ?_)) fun s ⟨hs, hr0⟩ ↦ ?_
  · rw [hA.m.regs .rdx (.lit 0) rfl]; rfl
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hr12, hlow] at this
    simp at this
    omega
  · show g19 x g 25 = _
    simp only [udivW, hrax, hr12, hlow, g19]
    rfl
  · show g19 x g 26 = _
    simp only [umodW, hrax, hr12, hlow, g19]
    rfl
  obtain ⟨hps, hms'⟩ := hs
  obtain ⟨S0, S1, hw, chk_19⟩ := walk_D19 x.tag
  refine walk_thenReach hp hw hA.wf ⟨rfl, trivial, trivial⟩ (by rw [hps, Nat.add_assoc]) hms'
    ⟨fun st1 ⟨hm, _, hpc⟩ hr1 ↦ ?_, fun st' ⟨_, hc, _⟩ _ ↦ ?_, trivial⟩
  · -- `malloc` of the buffer
    have hW := hm.sameOutside_within hA.wf (lim := L6') chk_19.1
    have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
    have hrt1 := rtNow_leaf hx rfl h21 hA hm hW hrt
    have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_19.2.1).trans h21
    obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh1, hthr⟩ := hrt1
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (8 * x.len) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ chk_19.2.2.1]
      show BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (g19 x g 25)) (BitVec.ofNat 64 102400) = _
      rw [show g19 x g 25 = BitVec.ofNat 64 x.q by simp [g19], trunc_q, mul_q]
    have hn : (reg st1.data .rdi).toNat = 8 * x.len := by
      rw [hrdi, BitVec.toNat_ofNat]
      have := q_le x
      unfold Ctx.len; omega
    refine (eventually_reaches (At2.call hA hm hpc (B := c36 x.tag) (hms σ) ⟨hx.rtPre hr hk1 hrtσ hown,
      by rw [hn]; have := hx.q_pos; unfold Ctx.len; omega,
      .of (by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; obtain ⟨h1, -, -, h4⟩ := hx.fr_toNat; have := x.fr.isLt; omega)
        (hm.df.trans hdf)⟩
      rfl (σ := σ36) (res := [(.rax, 22)]) (resM := []) (p := 7) (lim := L6') (clim := [])
      (cp := []) (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨
        (fun _ : BitVec 64 ↦ False) a ∨ (st1.data.dmem.get? a).isNone)
      chk_19.2.2.2 fun st2 ⟨hal, hdf2⟩ ↦ ?_)).mono fun st2 ⟨h, hr2⟩ ↦
        ⟨_, h, st1, hr0.trans hr1, hpc.1, hpc.2.trans h.pc.symm, hr2,
          by rw [rsp_cut h rfl rfl h.p.1.1.2.2.2.2.2.2, hr, BitVec.sub_add_cancel], h.m.regs .rax (.var 22) rfl⟩
    obtain ⟨σ', hrp, hres⟩ := RtNow.malloc (x := x) hlive hown
      (fun _ hb ↦ by cases hb) hthr hk1 hh1 hal
    have hB' : BaseG x (gC σ36 [(.rax, 22)] [] env st2.data) :=
      hB.congr fun j hj ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ⟨hx.callEff hA rfl rfl hB hm hr hrp.2.2.2.1 hrp.1.1 (rtKept hown hrp.1.2)
        fun a h ↦ rtFoot hown (G := fun _ ↦ False) (fun _ h ↦ h.elim) h,
      (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
      frameAlign_ok hx rfl rfl hB'.2.2.2.2.2.2,
      fun a h ↦ (covered_cov (gC_gok σ36 [(.rax, 22)] [] env st2.data) rfl
        (H' := Hs x (gC σ36 [(.rax, 22)] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
          fun h ↦ .inr (.inl h), ⟨hB', ?_, hdf2⟩, ?_⟩
    · show UnOp.apply .trunc .W32 (g19 x g 25) = _
      rw [show g19 x g 25 = BitVec.ofNat 64 x.q by simp [g19], trunc_q]
    · show (reg st2.data .rax = 0 ∧ _) ∨ (reg st2.data .rax ≠ 0 ∧ _)
      rw [hn] at hres
      rcases hres with ⟨h0, h⟩ | ⟨h0, -, hal8, h⟩
      · exact .inl ⟨h0, h⟩
      · refine .inr ⟨h0, hal8 3 (by decide) ?_, h⟩
        have := hx.q_pos
        unfold Ctx.len; omega
  · -- `depth` above `24`
    have h : SBool.eval ((c19 x.tag).envAt k (g19 x g) d0) _ = false := hc.1
    rw [le24 hx h4] at h
    exact absurd h (by decide)

/-- **From `c19`**: `24 / depth`, then `malloc` of the buffer. -/
theorem c19_step (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA0 : At2 k x.m0 48 x.Out (Hs x) (c19 x.tag) (P10 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c36 x.tag) (P36 x) g' st' (rtRel x.σ0.own)) st :=
  (c19_stepR hp hx hms hA0).mono fun _ ⟨g', h, _⟩ ↦ ⟨g', h⟩

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
