module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldFirst
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: a cut's known words, the runtime's calls

- `At2.refine`: a cut with more known words, which memory holds (the walks branch on them as
  literals).
- `lit_word`: a word a cut knows as a ghost, as the ghost's literal value.
- `base_mapped0`: the base regions are data memory at the entry, none born.
- `base_regs`, `base_regs3`, `frame_reg`, `frame_rsp`: a cut's regions, the addresses of the frame in registers.
- `fresh3`: a part of a block of the run as a cut's one new region; `ent_keep`: a block's entries under other writes.
- `rtEff`: a runtime call from a cut over the base regions as a callee's effect (`CallEff`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area)

set_option Elab.async false

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- **A cut with other known words**, which memory holds. -/
theorem At2.refine (hA : At2 k m0 fsz Out H A P g st rel) {ws : List Write}
    (hw : ∀ w ∈ ws, w ∈ A.words ∨ ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with words := ws } P g st rel := by
  refine ⟨hA.pc, hA.fixed, hA.wf, { hA.m with known := fun w hw' i hi ↦ ?_ }, hA.kept, hA.frame,
    hA.outer, hA.born, hA.p⟩
  rcases hw w hw' with h | h
  · exact hA.m.known w h i hi
  · exact h i hi

/-- **A word a cut knows as ghost `j`**, as the ghost's value `v`, a literal. -/
theorem lit_word (hA : At2 k m0 fsz Out H A P g st rel) {r o j v : Nat}
    (hmem : (⟨r, o, 8, .var j⟩ : Write) ∈ A.words) (hg : g j = BitVec.ofNat 64 v) :
    ∀ i < 8, st.data.dmem.get? ((A.envAt k g st.data).base r + BitVec.ofNat 64 (o + i)) =
      some (Sym.byteOf ((Sym.lit v).eval (A.envAt k g st.data)) i) := fun i hi ↦ by
  have := hA.m.known _ hmem i hi
  rw [show (Sym.var j).eval (A.envAt k g st.data) = g j from rfl, hg] at this
  exact this

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ σc σ2 : RtState} {T cp : BitVec 64} {d : MachineData}
  {tab : List E} {c : E} {m0 : MachineData}

/-- **The base regions are data memory at the entry.** -/
theorem base_mapped0 (hpre : FoldPre rt S σ T cp tab c m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)][r]? = some (b, n)) {i : Nat}
    (hi : i < n) : (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  have hn := hpre.nums
  have hr : r < 3 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  have hfb := fb_eq hn
  have hbo := bot_eq hn
  interval_cases r <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact stack_mapped hpre (d := m0) (fun _ h _ ↦ h) (a := Fb m0) (by omega) (by omega) i hi
  · exact hpre.out.1 i hi
  · exact (hpre.rt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).1.1 i hi

/-- **A byte of a base region is not the runtime's** at a later state of the run. -/
theorem base_not_own (hpre : FoldPre rt S σ T cp tab c m0) (hf : RunTo rt S σ m0 σc d) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)][r]? = some (b, n)) {i : Nat}
    (hi : i < n) (hout : ¬ Out S σ m0 (b + BitVec.ofNat 64 i)) : ¬ σc.own (b + BitVec.ofNat 64 i) :=
  fun ho ↦ by
    rcases hf.frame.2.2.2.2.1 _ ho with h | h | h
    · exact hout (.inl h)
    · exact not_isNone_of_isSome (base_mapped0 hpre hb hi) h
    · exact h

/-- **A runtime call** from a cut over the base regions, RSP the frame's base, after the run `hf`
to `σc`, the call's `RtPostRel` with gifts `G` in the call's ranges `clim` or in born bytes `X`, the released ones
in `X`: as a callee's effect, its footprint the runtime's memory, its stack, `X` and unmapped bytes. -/
theorem rtEff (hpre : FoldPre rt S σ T cp tab c m0) {env : Env}
    (hr : env.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)])
    {d1 d2 : MachineData} (hf : RunTo rt S σ m0 σc d1) (hrsp : rspOf d1 = Fb m0) {Sc : Nat} (hSc : Sc ≤ S)
    {G Gr : BitVec 64 → Prop} (hpost : RtPostRel rt Sc σc σ2 G Gr d1 d2)
    {clim : List (Nat × Nat × Nat)} {X : BitVec 64 → Prop} (hX : ∀ p, X p → Born σ m0 p)
    (hG : ∀ p, G p → InLim env clim p ∨ X p) (hGr : ∀ p, Gr p → X p)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬ Out S σ m0 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff env (Out S σ m0) m0 B g' p clim
      (fun a ↦ σc.own a ∨ scratch d1 Sc a ∨ X a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ.own) := by
  have hB : ∀ a, Born σ m0 a → σ.own a ∨ Unm m0 a := fun _ h ↦ h
  refine CallEff.of_rt_give hpost (hf.frame.keep.mono_rt fun a h ↦ h.elim id False.elim) (fun a h ↦ ?_)
    (fun a h ↦ .inl (.inl h)) (fun a h ↦ .inl (.inr (scratch_callee hpre hSc hrsp h).2)) hG
    (fun a h ↦ (hB a (hX a h)).imp_left .inl) (fun a h ↦ ⟨hGr a h, hB a (hX a (hGr a h))⟩) (fun r b n hb i hi ↦ ?_)
    fun r b n hb i hi h ↦ ?_
  · rcases hf.frame.2.2.2.2.1 a h with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact h'.elim
  · have ho := hout r b n hb i hi
    rw [hr] at hb
    exact hf.frame.1 _ (fun h ↦ h.elim (fun h ↦ ho (.inl h)) id) (base_mapped0 hpre hb hi)
  · have ho := hout r b n hb i hi
    rw [hr] at hb
    rcases h with h | h | h
    · exact base_not_own hpre hf hb hi ho h
    · exact ho (.inr (scratch_callee hpre hSc hrsp h).2)
    · rcases hX _ h with h' | h'
      · exact ho (.inl h')
      · exact not_isNone_of_isSome (base_mapped0 hpre hb hi) h'

/-- A cut over the base regions: its environment's regions. -/
theorem base_regs {A : Cut2} (hrs : A.rs = baseRs) {g : Nat → BitVec 64} (hfix : Fixed m0 400 g)
    (hl : g 18 = gotAddr "malloc") : (A.envAt k g d).regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := by
  have := regions_base (A := A.toCut) (l := []) (by rw [hrs]; rfl) hfix hl
  simpa using (show (A.envAt k g d).regions = A.toCut.regions g from rfl).trans this

/-- A cut over the base regions and one more, at the address of ghost `j`. -/
theorem base_regs3 {A : Cut2} {j sz : Nat} (hrs : A.rs = baseRs ++ [(j, sz)]) {g : Nat → BitVec 64} (hfix : Fixed m0 400 g)
    (hl : g 18 = gotAddr "malloc") :
    (A.envAt k g d).regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8), (g j, sz)] :=
  (show (A.envAt k g d).regions = A.toCut.regions g from rfl).trans (regions_base hrs hfix hl)

/-- A register that holds an address of the frame. -/
theorem frame_reg {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hb : env.base 0 = Fb m0) {r : Reg64}
    {o : Nat} (h : S'.reg r = some (.ptr 0 (o : Int))) : reg d' r = Fb m0 + BitVec.ofNat 64 o := by
  show d'.regs.get64 r = _
  rw [hm.regs r _ h]
  show env.base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [hb, BitVec.ofInt_natCast]

/-- RSP at a call from the frame. -/
theorem frame_rsp {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hb : env.base 0 = Fb m0)
    (h : S'.reg .rsp = some (.ptr 0 0)) : rspOf d' = Fb m0 := by
  exact (frame_reg (r := .rsp) (o := 0) hm hb h).trans (BitVec.add_zero _)

/-- **No byte that the function writes outside its blocks is a block's.** -/
theorem W_not_born (hpre : FoldPre rt S σ T cp tab c m0) {p : BitVec 64} (hp : W S m0 p) : ¬ Born σ m0 p :=
  hp.elim (fun h ↦ stack_not_born hpre (scratchRet_of_scratch hpre h)) fun h ↦ Area.not_born hpre.out h

/-- **No byte of a base region is a block's.** -/
theorem base_not_born (hpre : FoldPre rt S σ T cp tab c m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)][r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ Born σ m0 (b + BitVec.ofNat 64 i) := by
  have hmap := base_mapped0 hpre hb hi
  have hn := hpre.nums
  have hr : r < 3 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  have hfb := fb_eq hn
  have hbo := bot_eq hn
  interval_cases r <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · refine stack_not_born hpre ?_
    rw [scratchRet_num hn, fb_add' hn hi]
    omega
  · exact Area.not_born hpre.out (inRange_lt hi)
  · exact fun h ↦ h.elim ((hpre.rt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).2.2 i hi) (not_isNone_of_isSome hmap)

/-- A live block of the run: data memory, not wrapping, its bytes handed out since the entry. -/
theorem Run.block {bl : List (BitVec 64 × Nat)} (h : Run rt S σ m0 bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) :
    Mapped d.dmem b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧ b.2 < 2 ^ 56 ∧
      ∀ i < b.2, Born σ m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨σc, hf, hbl, -⟩ := h
  obtain ⟨h1, -, -, h3, -, h4⟩ := hf.frame.2.2.1.2.2 b (hbl b hb).1
  exact ⟨h1, h4, h3, fun i hi ↦ (hbl b hb).2 _ (inRange_lt hi)⟩

/-- **A region of a block of the run is the one new region of a cut** over the base regions. -/
theorem fresh3 (hpre : FoldPre rt S σ T cp tab c m0) {B : Cut2} {j sz : Nat} (hrs : B.rs = baseRs ++ [(j, sz)])
    (hbn : B.born = [3]) {g : Nat → BitVec 64} (hfix : Fixed m0 400 g) (hl : g 18 = gotAddr "malloc")
    {bl : List (BitVec 64 × Nat)} (hrun : Run rt S σ m0 bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) {o : Nat}
    (ho : o + sz ≤ b.2) (hj : g j = b.1 + BitVec.ofNat 64 o) (hsz : 0 < sz) : Fresh2 m0 d (Out S σ m0) B g 3 := by
  obtain ⟨hmap, hnw, -, hborn⟩ := hrun.block hb
  have hregs := regions_base hrs hfix hl
  have hadd : ∀ i, g j + BitVec.ofNat 64 i = b.1 + BitVec.ofNat 64 (o + i) := fun i ↦ by rw [hj, add_add]
  have hjn : (g j).toNat = b.1.toNat + o := by rw [hj, toNat_add_of_lt (by omega)]
  refine fresh2_new (by rw [hrs]; rfl) (by rw [hbn]; exact List.mem_singleton_self _) (b := g j) (n := sz)
    (by rw [hregs]; rfl) (fun i hi ↦ by rw [hadd]; exact hmap _ (by omega)) (by unfold NoWrap; omega)
    (fun r2 b2 n2 hne hb2 _ ↦ ?_) fun i hi ↦ by
      rw [hadd]
      exact (hborn _ (by omega)).elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (Option.isNone_iff_eq_none.mp h)
  rw [hregs] at hb2
  have hr2 : r2 < 3 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb2
    cases hb2
  rw [List.getElem?_append_left (by simpa using hr2)] at hb2
  have hn2 : 0 < n2 := by
    interval_cases r2 <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb2 <;> omega
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hsz hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨i', hi', he⟩ := addr_of_range h3 h4
  exact base_not_born hpre hb2 hi' (by rw [← he, hadd]; exact hborn _ (by omega))

/-- **Entries of a block** keep their values where only the stack and `out` change. -/
theorem ent_keep (hpre : FoldPre rt S σ T cp tab c m0) {a : BitVec 64} {e : E} {d' : MachineData} (h : EAt d.dmem a e)
    (hb : ∀ t < 24, Born σ m0 (a + BitVec.ofNat 64 t)) {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → W S m0 p) : EAt d'.dmem a e :=
  ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree h fun t ht ↦ hs _ fun hw ↦ W_not_born hpre (hW _ hw) (hb t ht)

/-- The frame as region 0, `out` as region 1: a walk's writes there are `W`'s. -/
theorem inLim_W (hn : Nums S m0 T cp tab) {env : Env} {l : List (BitVec 64 × Nat)}
    (hr : env.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] ++ l)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 400) {p : BitVec 64}
    (h : InLim env lim p) : W S m0 p := .inl (inLim0_scratch hn hr hl h)

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
