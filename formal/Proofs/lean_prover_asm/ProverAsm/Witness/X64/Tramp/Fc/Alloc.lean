module

public import ProverAsm.Witness.X64.Tramp.Fc.Slot
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: the slot's read and the block's allocations

- `c120_step`: from the gather's end, the slot's read (its base and stride, `depth`, as ghosts) and
  the state's `calloc` reach `c141`, or a stop entry (the slot's bounds check);
- `c141_step`: a failed allocation of the state reaches `handle_error`, else `u`'s `calloc` reaches
  `c147`;
- `c147_step`: a failed allocation of `u` reaches `handle_error`, else the walk reaches the slice's
  start (`c150`), with the three blocks live and `u` zeros.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne knownWord wordAt_known)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The task's slot: its base (ghost `35`), its stride (`36`), and `depth` (`37`). -/
def SlotG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 35 = x.slotBase (g 25).toNat ∧ g 36 = BitVec.ofNat 64 (x.written * 12800) ∧
    g 37 = BitVec.ofNat 64 x.depth

/-- A task's facts from the slot's read on, but the state's and `u`'s allocations. -/
def PT [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start (g 25).toNat d.dmem ∧ d.df = false ∧ SlotG x g ∧
    g 32 ≠ 0 ∧ Mapped d.dmem (g 32) 102400 ∧ NoWrap (g 32) 102400 ∧ InpOk x g d.dmem

/-- After the state's allocation (`c141`). -/
def P141 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT x g d ∧ Alloc x (g 33) [(g 32, 102400)] d.dmem

/-- After `u`'s allocation (`c147`): the state allocated, `u` allocated, zeros. -/
def P147 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT x g d ∧ g 33 ≠ 0 ∧ Mapped d.dmem (g 33) 102400 ∧ NoWrap (g 33) 102400 ∧
    Alloc x (g 34) [(g 33, 102400), (g 32, 102400)] d.dmem ∧
    (g 34 ≠ 0 → BytesAt d.dmem (g 34) (List.replicate 102400 0))

/-- At the slice's start (`c150`): the three blocks live, `u` zeros. -/
def P150 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT x g d ∧ g 33 ≠ 0 ∧ Mapped d.dmem (g 33) 102400 ∧ NoWrap (g 33) 102400 ∧
    g 34 ≠ 0 ∧ Mapped d.dmem (g 34) 102400 ∧ NoWrap (g 34) 102400 ∧
    BufIs d.dmem (g 34) 12800 (fun _ ↦ 0) ∧
    x.RtNow [(g 34, 102400), (g 33, 102400), (g 32, 102400)] d.dmem

/-- The inputs survive a change of memory that keeps their block. -/
theorem InpOk.of_same {x : Ctx} {g : Nat → BitVec 64} {d d' : DataMem} (h : InpOk x g d)
    (hs : ∀ i < 102400, d'.get? (g 32 + BitVec.ofNat 64 i) = d.get? (g 32 + BitVec.ofNat 64 i)) :
    InpOk x g d' := by
  unfold InpOk at *
  rw [← h]
  unfold decodeInputs
  refine congrArg Array.ofFn (funext fun j ↦ congrArg Vector.ofFn (funext fun l ↦ ?_))
  have := j.isLt
  have := l.isLt
  refine congrArg UInt64.ofNat (wordOf_congr fun b hb ↦ ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hs _ (by omega)

section
variable [Host] {k : Nat} {x : Ctx}

/-- The ghosts after the state's allocation, but its and the slot's. -/
theorem g141_other {env : Env} {d : MachineData} {i : Nat} (h1 : i ≠ 33) (h2 : i ≠ 35)
    (h3 : i ≠ 36) (h4 : i ≠ 37) : gC σ141 [(.rax, 33)] [] env d i = env.vars i := by
  simp only [gC_rax, h1, ↓reduceIte, sv, σ141, List.lookup, beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4, Option.getD_none]
  rfl

omit [Host] in
/-- The base ghosts after a call that changes none of them. -/
theorem baseG_of {g g' : Nat → BitVec 64} (hb : BaseG x g)
    (he : ∀ i ∈ [20, 21, 22, 23, 24, 26, 28], g' i = g i) : BaseG x g' := by
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hb
  exact ⟨⟨(he 20 (by simp)).trans f20, (he 21 (by simp)).trans f21⟩, (he 26 (by simp)).trans f26,
    (he 22 (by simp)).trans f22, (he 23 (by simp)).trans f23, (he 24 (by simp)).trans f24,
    (he 28 (by simp)).trans f28⟩

/-- The finished blocks survive a call of `calloc`. -/
theorem Ok.extCalloc (hx : Ok x) {t : Nat} (ht : t ≤ x.written) {m1 m2 : MachineData}
    (hrsp : rspOf m1 = x.fr - 8#64) (h : ExtDone x x.start t m1.dmem)
    (hs : SameOutside m1.dmem m2.dmem (fun a ↦ x.σ0.own a ∨ Unm x.m0 a ∨ scratch m1 x.S' a)) :
    ExtDone x x.start t m2.dmem :=
  h.frame ht hs fun a h hin ↦ by
    have ho := hx.extOff a hin
    rcases h with h | h | h
    · exact ho.2.1 h
    · exact (hx.blockOff (.inr h)).2.2.1 hin
    · exact ho.1 (hx.callee_out hrsp h).1

/-- **The slot's read and the state's allocation**: from `c120`, the walk reaches the call of
`calloc` and `c141` after it, or a stop entry. -/
theorem c120_step (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c120 (P120 x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 48 x.Out (Hh x) c141 (P141 x) g' st' ∧ g' 25 = g 25) ∨
        AtStop st') st := by
  obtain ⟨⟨hb, ht, hext, hdf, h30, h32, hmap, hnw, hrt, h39⟩, hinp⟩ := hA.p
  have f20 := hb.1.1
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  have hH : ∀ a, Hh x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  have hws := hx.wordsAt hA rfl rfl f20 hH
  have blk : ∀ p, InRange (g 32) 102400 p → x.σ0.own p ∨ Unm x.m0 p := fun p hp ↦
    rtNow_block hrt (List.mem_singleton_self _) hp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w120 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    (stopLeaf hp hx hA rfl f20 hm w120_regs.1 (by decide) hpc).mono fun _ h ↦ .inr h,
    fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c120.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8), (4, 56, 64), (4, 88, 104)])
    w120_within
  have hWs : ∀ a, InLim env [(4, 0, 8), (4, 56, 64), (4, 88, 104)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := c120) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 := hrt.frame hk1 hW fun a h ↦ hx.stackOff (hWs a h)
  have hext1 := hext.frame (Nat.le_of_lt htw) hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h)
  have hinp1 : InpOk x g st1.data.dmem := hinp.of_same fun i hi ↦ hW _ fun h ↦
    (hx.blockOff (blk _ (Run.inRange_add hi))).2.2.2 (hWs _ h)
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ w120_regs.2.1]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : NativeRustcX64.reg st1.data .rdi = 102400#64 := hm.regs .rdi _ w120_regs.2.2.1
  have hrsi : NativeRustcX64.reg st1.data .rsi = 1#64 := hm.regs .rsi _ w120_regs.2.2.2
  have hpc' : Stop.Ok env k st1 (.call "calloc" c141.i) := hpc
  have eg : ∀ d i, i ≠ 33 → i ≠ 35 → i ≠ 36 → i ≠ 37 →
      gC σ141 [(.rax, 33)] [] env d i = g i := fun d i h1 h2 h3 h4 ↦ g141_other h1 h2 h3 h4
  have hfix : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      FixedByte x (b + BitVec.ofNat 64 i) := fun r b n hr i hi ↦ by
    rcases regions_rs10 rfl hr with ⟨hr9, -⟩ | ⟨rfl, rfl, rfl⟩
    · exact regions_fixed9 hx hA (by rfl) rfl hb hr9 hr hi
    · rw [h39]
      obtain ⟨q, hq, j, hj, e⟩ := slotByte htw hi
      rw [e]; exact .inr (.inl ⟨q, hq, j, hj, rfl⟩)
  refine (calloc_call (A := c120) (B := c141) (σc := σ141) (j := 33)
    (lim := [(4, 0, 8), (4, 56, 64), (4, 88, 104)]) (S := w120.S1) (H' := Hh x) (P' := P141 x)
    hx hcal hA hfix hb hm hpc' hrsp hrdi hrsi hrt1 (hm.df.trans hdf) w120_call rfl rfl rfl
    (by decide) (by decide) (fun d a h ↦ ?_) fun st2 hres ↦ ?_).mono fun st2 h ↦ .inl ⟨_, h, rfl⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) w120_cov h)
    · refine .inr (.inl ?_)
      show x.Exts x.start (gC σ141 [(.rax, 33)] [] env d 25).toNat a
      rw [eg d 25 (by decide) (by decide) (by decide) (by decide)]
      exact h
  · obtain ⟨halloc, hs2, hk2, hdf2, hkeep⟩ := hres
    have e : ∀ i, i ≠ 33 → i ≠ 35 → i ≠ 36 → i ≠ 37 →
        gC σ141 [(.rax, 33)] [] env st2.data i = g i := eg st2.data
    have e25 := e 25 (by decide) (by decide) (by decide) (by decide)
    have e32 := e 32 (by decide) (by decide) (by decide) (by decide)
    have e33 : gC σ141 [(.rax, 33)] [] env st2.data 33 = NativeRustcX64.reg st2.data .rax := by
      simp [gC_rax, NativeRustcX64.reg]
    -- the slot's words, as loads
    have l35 : gC σ141 [(.rax, 33)] [] env st2.data 35 = x.slotBase (g 25).toNat := by
      simp only [gC_rax, show (35 : Nat) ≠ 33 by decide, ↓reduceIte, sv, σ141, List.lookup,
        show (35 == 35) = true from rfl, Option.getD_some, Sym.eval]
      rw [load_word (v := (x.slotBase (g 25).toNat).toNat) ?_ (hws _ (slot_mem htw).1),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show env.base 9 + BitVec.ofNat 64 0 = _
      rw [Env.base_eq (env := env) (b := g 39) (n := 16) rfl, h39, BitVec.add_zero]
    have l36 : gC σ141 [(.rax, 33)] [] env st2.data 36 = BitVec.ofNat 64 (x.written * 12800) := by
      simp only [gC_rax, show (36 : Nat) ≠ 33 by decide, ↓reduceIte, sv, σ141, List.lookup,
        show (36 == 35) = false from rfl, show (36 == 36) = true from rfl, Option.getD_some,
        Sym.eval]
      refine load_word ?_ (hws _ (slot_mem htw).2)
      show env.base 9 + BitVec.ofNat 64 8 = _
      rw [Env.base_eq (env := env) (b := g 39) (n := 16) rfl, h39, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    have l37 : gC σ141 [(.rax, 33)] [] env st2.data 37 = BitVec.ofNat 64 x.depth := by
      simp only [gC_rax, show (37 : Nat) ≠ 33 by decide, ↓reduceIte, sv, σ141, List.lookup,
        show (37 == 35) = false from rfl, show (37 == 36) = false from rfl,
        show (37 == 37) = true from rfl, Option.getD_some, Sym.eval]
      refine load_word ?_ (hws _ dp_mem)
      show env.base 7 + BitVec.ofNat 64 0 = _
      rw [Env.base_eq (env := env) (b := g 23) (n := 8) rfl, hb.2.2.2.1, BitVec.add_zero]
    have e29 := e 29 (by decide) (by decide) (by decide) (by decide)
    refine ⟨⟨baseG_of hb fun i hi ↦ ?_, ?_, ?_, hdf2, ⟨by rw [l35, e25], l36, l37⟩, ?_, ?_, ?_,
      ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact e _ (by decide) (by decide) (by decide) (by decide)
    · rw [TaskG, e25, e29]; exact ht
    · rw [e25]
      exact hx.extCalloc (Nat.le_of_lt htw) hrsp hext1 hs2
    · rw [e32]; exact h32
    · rw [e32]; exact fun j hj ↦ hk2 _ (hk1 _ (hmap j hj))
    · rw [e32]; exact hnw
    · rw [InpOk, e32, e25]
      exact hinp1.of_same fun i hi ↦ hkeep _ (List.mem_singleton_self _) i hi
    · rw [Alloc, e33, e32]
      rcases halloc with ⟨h0, hr⟩ | ⟨hne, hm', hnw', -, hr⟩
      · exact .inl ⟨h0, hr⟩
      · exact .inr ⟨hne, hm', hnw', hr⟩

/-- **The task's facts survive a walk's writes in the frame's region and a call of `calloc` after
them**, the ghosts kept but RAX's. -/
theorem PT.calloc (hx : Ok x) {g g' : Nat → BitVec 64} {d d1 d2 : MachineData} (h : PT x g d)
    (hblk : ∀ p, InRange (g 32) 102400 p → x.σ0.own p ∨ Unm x.m0 p)
    {W : BitVec 64 → Prop} (hW : SameOutside d.dmem d1.dmem W)
    (hWs : ∀ a, W a → scratchRet x.m0 x.S a) (hk1 : Kept d.dmem d1.dmem)
    (hrsp : rspOf d1 = x.fr - 8#64)
    (hs2 : SameOutside d1.dmem d2.dmem (fun a ↦ x.σ0.own a ∨ Unm x.m0 a ∨ scratch d1 x.S' a))
    (hk2 : Kept d1.dmem d2.dmem) (hdf2 : d2.df = false)
    (hkeep : ∀ i < 102400, d2.dmem.get? (g 32 + BitVec.ofNat 64 i) =
      d1.dmem.get? (g 32 + BitVec.ofNat 64 i))
    (he : ∀ i ∈ [20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 35, 36, 37], g' i = g i) :
    PT x g' d2 := by
  obtain ⟨hb, ht, hext, -, ⟨s35, s36, s37⟩, h32, hmap, hnw, hinp⟩ := h
  have e25 := he 25 (by simp)
  have e32 := he 32 (by simp)
  have htw : (g 25).toNat ≤ x.written := by have := ht.2.1; have := hx.inside; omega
  have hsub : [20, 21, 22, 23, 24, 26, 28] ⊆ [20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 35, 36, 37] := by
    decide
  refine ⟨baseG_of hb fun i hi ↦ he i (hsub hi), ?_, ?_,
    hdf2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TaskG, e25, he 29 (by simp)]; exact ht
  · rw [e25]
    exact hx.extCalloc htw hrsp (hext.frame htw hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h)) hs2
  · rw [SlotG, e25, he 35 (by simp), he 36 (by simp), he 37 (by simp)]; exact ⟨s35, s36, s37⟩
  · rw [e32]; exact h32
  · rw [e32]; exact fun j hj ↦ hk2 _ (hk1 _ (hmap j hj))
  · rw [e32]; exact hnw
  · rw [InpOk, e32, e25]
    exact (hinp.of_same fun i hi ↦ hW _ fun hw ↦
      (hx.blockOff (hblk _ (Run.inRange_add hi))).2.2.2 (hWs _ hw)).of_same hkeep

/-- A test of an allocation's result: the ghost `j` is not `0`. -/
theorem ne_of_test {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b)
    (hb : b = false) : env.vars j ≠ 0 := by
  subst hb
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
    BitVec.setWidth_eq, BitVec.and_self] at h
  intro h0
  rw [h0] at h
  exact absurd h (by decide)

/-- **`u`'s allocation**: from `c141`, a failed allocation of the state reaches `handle_error`,
else `u`'s `calloc` reaches `c147`. -/
theorem c141_step (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c141 (P141 x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 48 x.Out (Hh x) c147 (P147 x) g' st' ∧ g' 25 = g 25) ∨
        AtStop st') st := by
  obtain ⟨hT, halloc⟩ := hA.p
  have hb := hT.1
  have f20 := hb.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w141 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    (stopLeaf hp hx hA rfl f20 hm w141_regs.1 (by decide) hpc).mono fun _ h ↦ .inr h,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c141.envAt k g st.data
  have h33 : g 33 ≠ 0 := ne_of_test (env := env) hc.1 rfl
  obtain ⟨hne, hmap33, hnw33, hrt⟩ := halloc.resolve_left fun h ↦ h33 h.1
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8), (4, 48, 56)]) w141_within
  have hWs : ∀ a, InLim env [(4, 0, 8), (4, 48, 56)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := c141) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 := hrt.frame hk1 hW fun a h ↦ hx.stackOff (hWs a h)
  have blk32 : ∀ p, InRange (g 32) 102400 p → x.σ0.own p ∨ Unm x.m0 p := fun p hp ↦
    rtNow_block hrt (b := (g 32, 102400)) (by simp) hp
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ w141_regs.2.1]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : NativeRustcX64.reg st1.data .rdi = 102400#64 := hm.regs .rdi _ w141_regs.2.2.1
  have hrsi : NativeRustcX64.reg st1.data .rsi = 1#64 := hm.regs .rsi _ w141_regs.2.2.2
  have hpc' : Stop.Ok env k st1 (.call "calloc" c147.i) := hpc
  have eg : ∀ d i, i ≠ 34 → gC [] [(.rax, 34)] [] env d i = g i := fun d i h ↦ gC_other h
  refine (calloc_call (A := c141) (B := c147) (σc := []) (j := 34)
    (lim := [(4, 0, 8), (4, 48, 56)]) (S := w141.S1) (H' := Hh x) (P' := P147 x)
    hx hcal hA (fun r b n hr i hi ↦ regions_fixed hx hA rfl rfl hb hr hi) hb hm hpc' hrsp hrdi
    hrsi hrt1 (hm.df.trans hT.2.2.2.1) w141_call rfl rfl rfl (by decide) (fun _ _ ↦ rfl)
    (fun d a h ↦ ?_) fun st2 hres ↦ ?_).mono fun st2 h ↦ .inl ⟨_, h, rfl⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) w141_cov h)
    · refine .inr (.inl ?_)
      show x.Exts x.start (gC [] [(.rax, 34)] [] env d 25).toNat a
      rw [eg d 25 (by decide)]
      exact h
  · obtain ⟨halloc2, hs2, hk2, hdf2, hkeep⟩ := hres
    have e := eg st2.data
    have e34 : gC [] [(.rax, 34)] [] env st2.data 34 = NativeRustcX64.reg st2.data .rax := by
      simp [gC_rax, NativeRustcX64.reg]
    refine ⟨hT.calloc hx blk32 hW hWs hk1 hrsp hs2 hk2 hdf2
        (fun i hi ↦ hkeep (g 32, 102400) (by simp) i hi) fun i hi ↦ e i (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega),
      by rw [e 33 (by decide)]; exact h33,
      by rw [e 33 (by decide)]; exact fun j hj ↦ hk2 _ (hk1 _ (hmap33 j hj)),
      by rw [e 33 (by decide)]; exact hnw33, ?_, ?_⟩
    · rw [Alloc, e34, e 33 (by decide), e 32 (by decide)]
      rcases halloc2 with ⟨h0, hr⟩ | ⟨hne, hm', hnw', -, hr⟩
      · exact .inl ⟨h0, hr⟩
      · exact .inr ⟨hne, hm', hnw', hr⟩
    · rw [e34]
      rcases halloc2 with ⟨h0, -⟩ | ⟨-, -, -, hz, -⟩
      · exact fun h ↦ absurd h0 h
      · exact fun _ ↦ hz

/-- **To the slice**: from `c147`, a failed allocation of `u` reaches `handle_error`, else the walk
reaches `c150`. -/
theorem c147_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c147 (P147 x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 48 x.Out (Hh x) c150 (P150 x) g' st' ∧ g' 25 = g 25) ∨
        AtStop st') st := by
  obtain ⟨hT, h33, hmap33, hnw33, halloc, hz⟩ := hA.p
  have hb := hT.1
  have f20 := hb.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w147 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    (stopLeaf hp hx hA rfl f20 hm w147_rsp (by decide) hpc).mono fun _ h ↦ .inr h,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c147.envAt k g st.data
  have h34 : g 34 ≠ 0 := ne_of_test (env := env) hc.1 rfl
  obtain ⟨hne, hmap34, hnw34, hrt⟩ := halloc.resolve_left fun h ↦ h34 h.1
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 32, 40)]) w147_within
  have hWs : ∀ a, InLim env [(4, 32, 40)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := c147) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 := hrt.frame hk1 hW fun a h ↦ hx.stackOff (hWs a h)
  have blk : ∀ b ∈ [(g 34, 102400), (g 33, 102400), (g 32, 102400)], ∀ i < b.2,
      st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ hW _ fun hw ↦
      (hx.blockOff (rtNow_block hrt hb (Run.inRange_add hi))).2.2.2 (hWs _ hw)
  have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c150) hx (by rfl) rfl rfl
    (g := gOf [] env) hb fun q hq ↦ by cases hq
  obtain ⟨hb', ht, hext, hdf, hslot, h32, hmap, hnw, hinp⟩ := hT
  have hwr : (g 25).toNat ≤ x.written := by have := ht.2.1; have := hx.inside; omega
  refine .done _ (.inl ⟨_, hA.nextF hm hpc (B := c150) (σ := []) (p := 9) (lim := [(4, 32, 40)])
    w147_edge (fresh2_none (by decide)) hab.1 hab.2
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w147_cov (H' := Hh x (gOf [] env)) fun a h ↦ h)
    ⟨⟨hb', ht, hext.frame hwr hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h), hm.df.trans hdf,
      hslot, h32, fun j hj ↦ hk1 _ (hmap j hj), hnw, hinp.of_same (blk (g 32, 102400) (by simp))⟩, h33,
      fun j hj ↦ hk1 _ (hmap33 j hj), hnw33, h34, fun j hj ↦ hk1 _ (hmap34 j hj), hnw34, ?_,
      hrt1⟩, rfl⟩)
  refine Run.bufIs_zero fun i hi ↦ ?_
  have hi' : i < 102400 := by rw [List.length_replicate] at hi; exact hi
  show st1.data.dmem.get? (g 34 + BitVec.ofNat 64 i) = _
  rw [blk (g 34, 102400) (by simp) i hi']
  exact hz h34 i hi

end

end

end ProverAsm.Witness.X64.Tramp.Fc
