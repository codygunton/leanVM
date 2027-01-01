module

public import ProverAsm.Witness.X64.Tramp.Fc.HeadAlloc
public import ProverAsm.Witness.X64.Tramp.Fc.Stops
public import ProverAsm.Witness.X64.Confined
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: from the inputs' allocation to the gather

- `Ok.wordsAt`: the environment's words at a cut;
- `null_of_run`: the claim's stop after a failed `calloc` (`ClaimNull`), from a run of the code from the call's return;
- `c49_step`: a failed allocation of the inputs is such a stop, else the walk reaches the gather's start (`c52`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- At `c52`, the gather's start: the head's facts, the slots' array (ghost `30`), the inputs'
block, allocated, the task's slot (ghost `39`). -/
def P52 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start (g 25).toNat d.dmem ∧ d.df = false ∧ g 30 = x.arr ∧
    g 32 ≠ 0 ∧ Mapped d.dmem (g 32) 102400 ∧ NoWrap (g 32) 102400 ∧
    x.Held [(g 32, 102400)] ∧ g 39 = x.arr + BitVec.ofNat 64 (16 * (g 25).toNat)

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
/-- The slot of task `t`: its two words are the environment's. -/
theorem slot_mem {t : Nat} (ht : t < x.written) :
    (x.arr + BitVec.ofNat 64 (16 * t), (x.ext + BitVec.ofNat 64 (8 * 12800 * t)).toNat) ∈ x.ws ∧
      (x.arr + BitVec.ofNat 64 (16 * t + 8), x.written * 12800) ∈ x.ws := by
  have hm : ∀ q, q ∈ ((List.range x.written).flatMap fun g ↦
      [(x.arr + BitVec.ofNat 64 (16 * g), (x.ext + BitVec.ofNat 64 (8 * 12800 * g)).toNat),
        (x.arr + BitVec.ofNat 64 (16 * g + 8), x.written * 12800)]) → q ∈ x.ws := fun q h ↦ by
    simp only [Ctx.ws, fromCommittedWords, slotsWords, List.mem_append]
    exact .inr (.inr h)
  constructor <;> refine hm _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, by simp⟩)

omit [Host] in
/-- **A byte of task `t`'s slot** is a byte of an environment word. -/
theorem slotByte {t : Nat} (ht : t < x.written) {j : Nat} (hj : j < 16) :
    ∃ q ∈ x.ws, ∃ i < 8,
      x.arr + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := by
  by_cases h8 : j < 8
  · exact ⟨_, (slot_mem ht).1, j, h8, rfl⟩
  · refine ⟨_, (slot_mem ht).2, j - 8, by omega, ?_⟩
    simp only
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega

/-- **The environment's words at a cut from the head on**: its dirty ranges on the claim's stack,
its heap part in the extent. -/
theorem Ok.wordsAt (hx : Ok x) {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.ext (8 * (25 * (12800 * x.written))) a) :
    ∀ q ∈ x.ws, WordAt st.data.dmem q.1 8 q.2 := by
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have reg : ∀ r < 9, ∀ b sz, (c.regions g)[r]? = some (b, sz) → b = g (rs9[r]!).1 := fun r hr b sz h ↦ by
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) hr, hrs] at h
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
      simp [rs9, rs6] at h
      exact h.1.symm
  intro q hq
  refine WordAt.of_sameOutside (hx.words q hq) hA.frame fun i hi _ h ↦ ?_
  rcases h with ⟨r, hr, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [hd] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have e := reg 0 (by decide) b sz hb
      rw [e, show (rs9[0]!).1 = 17 from rfl, g17] at h1 h2
      exact (hx.wordByte hq hi).2.1 (hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2)
    · have e := reg 4 (by decide) b sz hb
      exact (hx.wordByte hq hi).2.1 (hx.frameIn (b := b) (by rw [e]; exact h20) (lo := 0)
        (hi := 1416) (by decide) h1 h2)
  · exact hx.wordsExt q hq i hi (hH _ h)
  · exact (hx.wordByte hq hi).2.2.2 h
  · have := (hx.wordByte hq hi).1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Host] in
/-- The regions of the gather's cuts. -/
theorem regions_rs10 {c : Cut2} (hc : c.rs = rs10) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r < 9 ∧ (c49.regions g)[r]? = some (b, n)) ∨ (r = 9 ∧ b = g 39 ∧ n = 16) := by
  by_cases hr : r < 9
  · refine .inl ⟨hr, ?_⟩
    rw [Cut.regions_get, hc] at h
    rw [Cut.regions_get, show c49.rs = rs9 from rfl]
    rwa [rs10, List.getElem?_append_left (by simpa [rs9, rs6] using hr)] at h
  · refine .inr ?_
    rw [Cut.regions_get, hc] at h
    match r, hr with
    | 9, _ => simp [rs10, rs9, rs6] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
    | r + 10, _ => simp [rs10, rs9, rs6] at h

omit [Host] in
theorem shl4 (a : BitVec 64) : a <<< 4 = BitVec.ofNat 64 (16 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The 8 bytes below the frame, where a call pushes its return address: the claim's to read and write. -/
theorem Ok.belowIn8 (hx : Ok x) {m : MachineData} (hrsp : rspOf m = x.fr) (bs : List (BitVec 64 × Nat)) : ∀ i < 8,
    AllocRd x.S x.R x.W x.m0 bs (rspOf m - 8#64 + BitVec.ofNat 64 i) ∧ AllocWr x.S x.W x.m0 bs (rspOf m - 8#64 + BitVec.ofNat 64 i) :=
  fun i hi ↦ by
    have h := (hx.frameByte (i := i) (by omega)).2.1
    rw [hrsp]
    exact ⟨.inr (.inr (.inl h)), .inr (.inl h)⟩

omit [Host] in
/-- A test of an allocation's result: the ghost `j` is `0`. -/
theorem eq_of_test [Kraken.Labels] {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = true) : env.vars j = 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.and_self] at h
  exact eq_of_beq h

/-- **The claim's stop after one of its `calloc`s failed**: from a run of the code alone that starts at the call's return, with RAX `0`. -/
theorem null_of_run {bs : List (BitVec 64 × Nat)} {i : Nat} (hi : i ∈ [49, 141, 147]) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    {Q : MachineState → Prop} (h : Eventually (x.code bs) (fun st' ↦ Q st' ∨ reg st.data .rax = 0 ∧ FailStop st') st) :
    Eventually (x.tr bs) (fun st' ↦ Q st' ∨ ClaimNull (fcCalls k) st') st :=
  toRun ((eventually_reachesAcc h).monoR fun _ ⟨h, hr⟩ ↦ h.imp_right fun ⟨h0, hf⟩ ↦ ⟨_, List.mem_map_of_mem hi, st, hpc, h0, hr, ⟨hf.1, hf.2.1⟩, hf.2.2⟩)

/-- **To the gather**: from `c49`, a failed allocation is the claim's stop, else the walk
reaches `c52`. -/
theorem c49_step (hp : Placed code k) (hx : Ok x) {bs : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c49 (P49 x bs) g st (rtRel x.Oth)) :
    Eventually (x.tr bs)
      (fun st' ↦ (∃ g', At2 k x.m0 48 x.Out (Hh x) c52 (P52 x) g' st' (rtRel x.Oth) ∧ g' 25 = g 25 ∧ bs = [(g' 32, 102400)]) ∨
        ClaimNull (fcCalls k) st') st := by
  obtain ⟨hb, ht, hext, hdf, halloc⟩ := hA.p
  have f20 := hb.1.1
  have hwr : (g 25).toNat ≤ x.stop := Nat.le_of_lt ht.2.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  have hws := hx.wordsAt hA rfl rfl f20 fun a h ↦ hx.exts_in h
  have hk0 := hA.kept.off
  refine null_of_run (by decide) hA.pc (At2.walkR (fun _ _ h ↦ h) hp hA (cut_in hx hA rfl rfl rfl hb bs) (cuts := cuts) (jt := jumpTable code) w49
    ⟨trivial, trivial, trivial⟩ ?_)
  let env := c49.envAt k g st.data
  have frm : ∀ i < 1416, (st.data.dmem.get? (x.fr - 8#64 + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    hk0 _ (hx.stackOff (hx.frameByte hi).2.1).1 (hx.stackMapped (hx.frameByte hi).2.1)
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `handle_error`
    have h0 : reg st.data .rax = 0 := (hA.m.regs .rax (.var 32) rfl).trans (eq_of_test hc.1)
    have hdi : reg st1.data .rdi = 8#64 := hm.regs .rdi _ w49_rdi
    have hrsp : rspOf st1.data = x.fr := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ w49_rsp]
      show env.base 4 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
        show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc hrsp hdi
    subst hpc
    have hnw := hx.frameNoWrap
    refine (stop_at (halloc.resolve_right fun h ↦ h.1 (eq_of_test hc.1)).2 hp (by decide : 949 ∈ stopSites) (m := d1) (by rw [hdi]; decide) ?_ ?_ (hx.belowIn8 hrsp bs)).monoR fun _ h ↦ .inr ⟨h0, h⟩
    · rw [hrsp]
      exact fun i hi ↦ hm.kept_ro hA.wf _ (frm i (by omega))
    · rw [hrsp]
      unfold NoWrap at hnw ⊢
      omega
  · -- the gather's start
    simp only [CondsOk, AllOf] at hc
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 40, 48)]) w49_within
    have hWs : ∀ a, InLim env [(4, 40, 48)] a → scratchRet x.m0 x.S a :=
      fun a h ↦ hx.frameLim (c := c49) rfl f20 (by decide) h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have g24 : g 24 = x.sl := hb.2.2.2.2.1
    have harr : (x.sl + 8#64, x.arr.toNat) ∈ x.ws := by
      simp [Ctx.ws, fromCommittedWords, slotsWords]
    have el : env.load 8 8 8 = x.arr := by
      have hw : WordAt env.mem0 (env.base 8 + BitVec.ofNat 64 8) 8 x.arr.toNat := by
        rw [show env.base 8 = g 24 from rfl, g24]; exact hws _ harr
      rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e30 : gOf σ52 env 30 = x.arr := el
    have e39 : gOf σ52 env 39 = x.arr + BitVec.ofNat 64 (16 * (g 25).toNat) := by
      show Sym.eval env (.bin .add .W64 (.load 8 8 8) (.bin .shl .W64 (.var 25) (.lit 4))) = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [el, ← shl4]
      rfl
    have h32 : g 32 ≠ 0 := by
      have h := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
        BitVec.setWidth_eq, BitVec.and_self] at h
      intro h0
      rw [show env.vars 32 = g 32 from rfl, h0] at h
      exact absurd h (by decide)
    obtain ⟨hne, hmap, hnw, -, hrt, hbs⟩ := halloc.resolve_left fun h ↦ h32 h.1
    have eg : ∀ i ∈ [20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 17, 5, 18, 19], (gOf σ52 env) i = g i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> rfl
    obtain ⟨g17, -, -, -⟩ := base_ghosts hx hA (by rfl) rfl
    have slotB : ∀ j < 16, ∃ q ∈ x.ws, ∃ i < 8,
        gOf σ52 env 39 + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := fun j hj ↦ by
      rw [e39]; exact slotByte htw hj
    have hfr : Fresh2 x.m0 st1.data x.Out c52 (gOf σ52 env) 9 := by
      intro r hr b n hb'
      rcases regions_rs10 rfl hb' with ⟨hr9, -⟩ | ⟨rfl, rfl, rfl⟩
      · omega
      refine ⟨fun j hj ↦ ?_, by rw [e39]; exact hx.slotNoWrap _ htw, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun _ j hj ↦ ?_, fun h ↦ by cases h⟩
      · obtain ⟨q, hq, i, hi, e⟩ := slotB j hj
        rw [e]; exact hk1 _ (hk0 _ (hx.wordByte hq hi).2.2.1 (hx.wordByte hq hi).1)
      · have hro' : r2 ∉ c52.ro := hro.resolve_left (by decide)
        rcases regions_rs10 rfl hb2 with ⟨hr2, hb2'⟩ | ⟨rfl, -⟩
        · rcases regions_rs9 (c := c49) rfl hb2' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
              ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · rw [eg 17 (by simp), g17]
            exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ by
              obtain ⟨q, hq, i', hi', e'⟩ := slotB i hi
              exact (hx.wordByte hq hi').2.1 (e' ▸ e ▸ (hx.pushByte hj).2)
          iterate 3 exact absurd (by decide) hro'
          · rw [eg 20 (by simp), f20]
            exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ by
              obtain ⟨q, hq, i', hi', e'⟩ := slotB i hi
              exact (hx.wordByte hq hi').2.1 (e' ▸ e ▸ (hx.frameByte hj).2.1)
          iterate 4 exact absurd (by decide) hro'
        · exact absurd rfl hne
      · obtain ⟨q, hq, i, hi, e⟩ := slotB j hj
        rw [e]; exact (hx.wordByte hq hi).2.2.2
    have hb' : BaseG x (gOf σ52 env) := by
      obtain ⟨⟨f20', f21⟩, f26, f22, f23, f24, f28⟩ := hb
      exact ⟨⟨(eg 20 (by simp)).trans f20', (eg 21 (by simp)).trans f21⟩, (eg 26 (by simp)).trans f26,
        (eg 22 (by simp)).trans f22, (eg 23 (by simp)).trans f23, (eg 24 (by simp)).trans f24,
        (eg 28 (by simp)).trans f28⟩
    have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c52) hx (by rfl) rfl rfl hb'
      fun q hq ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        show Sym.eval (c52.envAt k (gOf σ52 env) st1.data) slotAddr = gOf σ52 env 39 + BitVec.ofInt 64 0
        simp only [slotAddr, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e39,
          show (c52.envAt k (gOf σ52 env) st1.data).vars 30 = gOf σ52 env 30 from rfl, e30,
          show (c52.envAt k (gOf σ52 env) st1.data).vars 25 = gOf σ52 env 25 from rfl, eg 25 (by simp), ← shl4]
        rfl
    refine .done _ (.inl ⟨_, hA.nextF hm hpc (B := c52) (σ := σ52) (p := 9) (lim := [(4, 40, 48)])
      w49_edge hfr hab.1 hab.2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w49_cov (H' := Hh x (gOf σ52 env)) fun a h ↦ by
        show x.Exts x.start (gOf σ52 env 25).toNat a
        rw [eg 25 (by simp)]; exact h) ?_, rfl, hbs⟩)
    have hk : Kept st.data.dmem st1.data.dmem := hk1
    refine ⟨hb', by rw [TaskG, eg 25 (by simp), eg 29 (by simp)]; exact ht, ?_,
      hm.df.trans hdf, e30, by rw [eg 32 (by simp)]; exact hne, ?_, ?_, ?_,
      by rw [eg 25 (by simp)]; exact e39⟩
    · rw [eg 25 (by simp)]
      exact hext.frame hx hwr hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
    · rw [eg 32 (by simp)]; exact fun j hj ↦ hk _ (hmap j hj)
    · rw [eg 32 (by simp)]; exact hnw
    · rw [eg 32 (by simp)]; exact hrt

end

end

end ProverAsm.Witness.X64.Tramp.Fc
