module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The calls of a function of the kit (x86-64)

- `Fun.Held`: the blocks in the function's hands.
- `Fun.At.pre`: at a call from the frame's base, the callee's entry (`FnPre`) and its place in the caller's walk. The callee may write bytes
  of the caller's `W`, or of its frame above the return slot.
- `Fun.Held.after`: at the callee's return, the blocks and the bytes that the caller knows (`Framed`).
- `CallBack.framed`: a call of the allocator in the same form. `go_call`: the end of a segment at it. `Fun.At.heap`: what each asks of the state.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **The blocks `cur` in the function's hands**, in memory `d`: apart from its own bytes and from each other. -/
structure Fun.Held [Kraken.Labels] (x : Fun) (cur : List Region) (d : DataMem) : Prop where
  own : x.Cur cur d
  pos : ∀ b ∈ cur, b.1 ≠ 0 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64
  apart : cur.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2

/-- **What a callee may write**: bytes of the caller's `W`, or of its frame above the return slot. -/
def Fun.Lent (x : Fun) (W' : BitVec 64 → Prop) : Prop :=
  ∀ q, W' q → x.W q ∨ ∃ i, 8 ≤ i ∧ i < x.F + 8 ∧ q = x.base + BitVec.ofNat 64 i

end

public section

theorem apart_symm {b b' : Region} (h : Apart b.1 b.2 b'.1 b'.2) : Apart b'.1 b'.2 b.1 b.2 := h.symm

/-- Two blocks of a list of blocks apart. -/
theorem pairwise_ne {l : List Region} (h : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) :
    ∀ b ∈ l, ∀ b' ∈ l, b ≠ b' → Apart b.1 b.2 b'.1 b'.2 := by
  induction l with
  | nil => intro b hb; cases hb
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    intro b hb b' hb' hne
    rcases List.mem_cons.mp hb with e | hb1 <;> rcases List.mem_cons.mp hb' with e' | hb2
    · exact absurd (e.trans e'.symm) hne
    · exact e ▸ h1 b' hb2
    · exact e' ▸ (h1 b hb1).symm
    · exact ih h2 b hb1 b' hb2 hne

section
variable [Kraken.Labels] {x : Fun} {old cur cs cs' rest : List Region} {W' : BitVec 64 → Prop} {d d' : DataMem} {d1 : MachineData}

theorem Fun.Held.perm {cur' : List Region} (h : x.Held cur d) (hp : cur.Perm cur') : x.Held cur' d :=
  ⟨h.own.perm hp, fun b hb ↦ h.pos b (hp.mem_iff.mpr hb), (hp.pairwise_iff fun h ↦ h.symm).mp h.apart⟩

theorem Fun.Held.kept (h : x.Held cur d) (hk : Kept d d') : x.Held cur d' := ⟨h.own.kept hk, h.pos, h.apart⟩

theorem Fun.Held.blocksIn (h : x.Held cur d) : BlocksIn d cur := fun b hb ↦
  ⟨(h.pos b hb).1, (h.pos b hb).2.1, (h.own b hb).1, (h.own b hb).2.1, (h.pos b hb).2.2⟩

/-- Two parts of the blocks have no common byte. -/
theorem Fun.Held.sep (h : x.Held (cs ++ rest) d) {q : BitVec 64} (hq : InWords cs q) : ¬ InWords rest q := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hq
  have hap := (List.pairwise_append.mp h.apart).2.2 a ha b hb
  have n1 := (h.own a (List.mem_append_left _ ha)).2.1
  have n2 := (h.own b (List.mem_append_right _ hb)).2.1
  unfold NoWrap at n1 n2
  unfold Apart at hap
  rw [inRange_iff n1] at ha'
  rw [inRange_iff n2] at hb'
  omega

/-- What the caller reads with the blocks `rest`. -/
theorem Fun.rd_split {q : BitVec 64} (h : AllocRd (x.S + x.F) x.R x.W x.m0 rest q) : x.Own q ∨ InWords rest q := by
  rcases h with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inr h

theorem Fun.Held.off (h : x.Held (cs ++ rest) d) : ∀ q, InWords cs q → ¬ AllocRd (x.S + x.F) x.R x.W x.m0 rest q := fun q hq hr ↦ by
  rcases Fun.rd_split hr with hr | hr
  · obtain ⟨b, hb, hq⟩ := hq
    exact (h.own b (List.mem_append_left _ hb)).2.2 q hq hr
  · exact h.sep hq hr

/-- What the function only reads is none of the bytes that it writes, nor its stack's. -/
theorem Fun.Ok.rd (h : x.Ok old) {q : BitVec 64} (hq : x.R q ∨ HeapGot q) : x.Own q ∧ ¬ x.W q ∧ ¬ scratchRet x.m0 (x.S + x.F) q := by
  rcases hq with hq | hq
  · exact ⟨.inl hq, fun hw ↦ (h.fn.sep q hw).1 hq, (h.fn.own q (.inl hq)).2⟩
  · obtain ⟨l, hl, hne, hin⟩ := id hq
    refine ⟨.inr (.inr (.inr (.inl hq))), fun hw ↦ ?_, (h.fn.got l hl hne).2.2 q hin⟩
    obtain ⟨i, hi, rfl⟩ := at_off hin
    refine (h.fn.sep _ hw).2 l hl i hi ?_
    unfold InRange
    rw [BitVec.sub_self]
    decide

/-- A byte of the frame above the return slot is none of the callee's stack. -/
theorem Fun.Ok.above (h : x.Ok old) (hsp : rspOf d1 = x.base) {i : Nat} (h8 : 8 ≤ i) (hi : i < x.F + 8) :
    ¬ scratchRet d1 x.S (x.base + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, -, h4⟩ := h.rsp
  unfold scratchRet InRange
  rw [hsp, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h4]
  omega

/-- What a callee may write is the caller's own, off the callee's stack. -/
theorem Fun.Lent.own (hW : x.Lent W') (h : x.Ok old) (hsp : rspOf d1 = x.base)
    (hsr : ∀ q, scratchRet d1 x.S q → scratchRet x.m0 (x.S + x.F) q) {q : BitVec 64} (hq : W' q) :
    (x.W q ∨ scratchRet x.m0 (x.S + x.F) q) ∧ (x.m0.dmem.get? q).isSome ∧ ¬ scratchRet d1 x.S q := by
  rcases hW q hq with hw | ⟨i, h8, hi, rfl⟩
  · obtain ⟨h1, h2⟩ := h.fn.own q (.inr hw)
    exact ⟨.inl hw, h1, fun hs ↦ h2 (hsr q hs)⟩
  · exact ⟨.inr (frame_scr h.fn hi), (clean_frame h.fn).2.1 i hi, h.above hsp h8 hi⟩

end

section
variable [Host] {x : Fun} {old cur cs cs' rest : List Region} {W' : BitVec 64 → Prop} {d2 : DataMem} {d1 : MachineData} {k : Nat} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **At a call**, from the frame's base: the callee's entry, and its place in the walk. -/
theorem Fun.At.pre (hA : x.At k cur A P g st) (h : x.Ok old) (hF : 0 < x.F) (h16 : x.F % 16 = 0)
    (hgs : ∀ q, scratchRet x.m0 (x.S + x.F) q → GotApart q 1) (hk1 : Kept st.data.dmem d1.dmem) (hheld : x.Held (cs ++ rest) d1.dmem)
    (hro : ∀ q, HeapGot q → d1.dmem.get? q = x.m0.dmem.get? q) (hsp : rspOf d1 = x.base) (hdf : d1.df = false) (hW : x.Lent W') :
    FnPre x.S x.R W' cs d1 ∧ CallIn (x.S + x.F) x.R x.W x.m0 rest x.S x.R W' d1 := by
  obtain ⟨hso, hsr⟩ := h.stack hsp hF fun q hq hmq ↦ hk1 _ (hA.mapped hq hmq)
  have hWo : ∀ {q}, W' q → _ := fun {q} hq ↦ hW.own h hsp hsr hq
  have hown : ∀ {q}, AllocRd x.S x.R W' d1 [] q → x.Own q := fun h ↦ by
    rcases h with h | h | h | h | ⟨b, h, -⟩
    · exact .inl h
    · exact (hWo h).1.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inl (hsr _ h)))
    · exact .inr (.inr (.inr (.inl h)))
    · cases h
  refine ⟨⟨hso, ?_, hdf, fun l hl hne ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ⟨fun b hb ↦ ?_, pairwise_ne (List.pairwise_append.mp hheld.apart).1⟩⟩,
    ⟨fun _ h ↦ h, fun q hq ↦ (hWo hq).1.imp_right .inl, hsr⟩⟩
  · obtain ⟨r1, r2, -, r4⟩ := h.rsp
    have hal := h.fn.align
    rw [hsp, r4]
    omega
  · obtain ⟨g1, g2, g3⟩ := h.fn.got l hl hne
    exact ⟨g1.of_agree fun i hi ↦ hro _ ⟨l, hl, hne, inRange_base_add hi⟩, g2, fun q hq h ↦ g3 q hq (hsr q h)⟩
  · rcases hq with hq | hq
    · obtain ⟨h1, h2⟩ := h.fn.own q (.inl hq)
      exact ⟨hk1 q (hA.mapped (.inl hq) h1), fun h ↦ h2 (hsr q h)⟩
    · obtain ⟨h1, h2, h3⟩ := hWo hq
      exact ⟨hk1 q (hA.mapped (hown (.inr (.inl hq))) h2), h3⟩
  · rcases (hWo hq).1 with hw | hw
    · exact h.fn.sep q hw
    · exact ⟨fun hr ↦ (h.fn.own q (.inl hr)).2 hw, hgs q hw⟩
  · have hb' : b ∈ cs ++ rest := List.mem_append_left _ hb
    obtain ⟨p1, p2, p3⟩ := hheld.pos b hb'
    obtain ⟨o1, o2, o3⟩ := hheld.own b hb'
    exact ⟨p1, p2, o1, o2, p3, fun q hq h ↦ o3 q hq (hown h)⟩

omit [Host] in
/-- **At the return of the callee**, which leaves the blocks `cs'`. -/
theorem Fun.Held.after [Kraken.Labels] (hheld : x.Held (cs ++ rest) d1.dmem) (h : x.Ok old) (hsp : rspOf d1 = x.base)
    (hsr : ∀ q, scratchRet d1 x.S q → scratchRet x.m0 (x.S + x.F) q) (hW : x.Lent W')
    (hf : Framed (x.S + x.F) x.R x.W x.m0 rest x.S W' d1 d1.dmem cs' d2) (hb : BlocksIn d2 cs')
    (h1 : cs'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : x.Held (cs' ++ rest) d2 ∧
      (∀ q, x.R q ∨ HeapGot q → d2.get? q = d1.dmem.get? q) ∧ (∀ q, x.W q → ¬ W' q → d2.get? q = d1.dmem.get? q) ∧
      (∀ i, 8 ≤ i → i < x.F + 8 → ¬ W' (x.base + BitVec.ofNat 64 i) →
        d2.get? (x.base + BitVec.ofNat 64 i) = d1.dmem.get? (x.base + BitVec.ofNat 64 i)) ∧
      ∀ q, InWords rest q → d2.get? q = d1.dmem.get? q := by
  have hrest : ∀ {q}, InWords rest q → ¬ x.Own q := fun ⟨b, hb, hq⟩ ↦ (hheld.own b (List.mem_append_right _ hb)).2.2 _ hq
  have hin : ∀ {q}, InWords rest q → AllocRd (x.S + x.F) x.R x.W x.m0 rest q := fun h ↦ .inr (.inr (.inr (.inr h)))
  have hWo : ∀ {q}, x.W q ∨ scratchRet x.m0 (x.S + x.F) q → x.Own q := fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  refine ⟨⟨fun b hb' ↦ ?_, fun b hb' ↦ ?_, List.pairwise_append.mpr ⟨h1, (List.pairwise_append.mp hheld.apart).2.1, fun b hb1 b' hb2 ↦ ?_⟩⟩,
    fun q hq ↦ ?_, fun q hq hw ↦ ?_, fun i h8 hi hw ↦ ?_, fun q hq ↦ ?_⟩
  · rcases List.mem_append.mp hb' with hb1 | hb1
    · obtain ⟨-, -, b3, b4, -⟩ := hb b hb1
      exact ⟨b3, b4, fun q hq ho ↦ hf.off q ⟨b, hb1, hq⟩ (AllocRd.nil ho)⟩
    · obtain ⟨o1, o2, o3⟩ := hheld.own b (List.mem_append_right _ hb1)
      exact ⟨fun i hi ↦ hf.mapped _ (hin ⟨b, hb1, inRange_base_add hi⟩) (o1 i hi), o2, o3⟩
  · rcases List.mem_append.mp hb' with hb1 | hb1
    · obtain ⟨b1, b2, -, -, b5⟩ := hb b hb1
      exact ⟨b1, b2, b5⟩
    · exact hheld.pos b (List.mem_append_right _ hb1)
  · refine Classical.byContradiction fun hn ↦ ?_
    obtain ⟨-, b2, -, b4, -⟩ := hb b hb1
    obtain ⟨-, p2, -⟩ := hheld.pos b' (List.mem_append_right _ hb2)
    obtain ⟨-, o2, -⟩ := hheld.own b' (List.mem_append_right _ hb2)
    obtain ⟨a, h2, h3⟩ := common_of_not_apart b2 p2 hn
    exact hf.off a ⟨b, hb1, (inRange_iff b4).mpr h2⟩ (hin ⟨b', hb2, (inRange_iff o2).mpr h3⟩)
  · obtain ⟨r1, r2, r3⟩ := h.rd hq
    exact hf.same q (AllocRd.nil r1) (fun h' ↦ (hW.own h hsp hsr h').1.elim r2 r3) fun h' ↦ r3 (hsr q h')
  · exact hf.same q (.inr (.inl hq)) hw fun h' ↦ (h.fn.own q (.inr hq)).2 (hsr q h')
  · exact hf.same _ (.inr (.inr (.inl (frame_scr h.fn hi)))) hw (h.above hsp h8 hi)
  · exact hf.same q (hin hq) (fun h' ↦ hrest hq (hWo (hW.own h hsp hsr h').1)) fun h' ↦ hrest hq (.inr (.inr (.inl (hsr q h'))))

omit [Host] in
/-- **A call of the allocator** as the call of a function that leaves the blocks `cs'`. -/
theorem _root_.ProverAsm.Runtime.CallBack.framed [Kraken.Labels] {S S' : Nat} {R W X : BitVec 64 → Prop} {m : MachineData}
    {st st' : MachineState} (h : CallBack S S' R W m rest X st st') (hX : ∀ q, X q → W' q)
    (hoff : ∀ q, InWords cs' q → ¬ AllocRd S R W m rest q) : Framed S R W m rest S' W' st.data st.data.dmem cs' st'.data.dmem :=
  ⟨fun q hq hw hs ↦ h.mem q hq (fun h ↦ hs (BarFix.toRet h)) fun h ↦ hw (hX q h), h.mapped, hoff⟩

/-- **At a call of the allocator**, from the frame's base. -/
theorem Fun.At.heap (hA : x.At k cur A P g st) (h : x.Ok old) (hF : 0 < x.F) {rt : Runtime} (hbud : rt.budget ≤ x.S) {st1 : MachineState}
    (hk1 : Kept st.data.dmem st1.data.dmem) (hsp : rspOf st1.data = x.base) (hdf : CallRule st1.data) :
    HeapCall rt (x.S + x.F) x.S x.m0 st1 := by
  obtain ⟨hso, hsr⟩ := h.stack hsp hF fun q hq hmq ↦ hk1 _ (hA.mapped hq hmq)
  exact ⟨hbud, hso, hsr, hdf⟩

/-- **The end of a segment** at a call of the allocator. -/
theorem go_call {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData} {stop : MachineState → Prop}
    {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat} {st1 : MachineState}
    (h : AllocCall rt S tb R W m cur st1 fun bs' st' ↦ AllocGo rt S tb R W m (fun _ _ ↦ True) stop End n bs' st') :
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End (n + 1) cur st1 := by
  rw [AllocGo]
  exact .done _ (.inr ⟨.refl _, h.mono fun _ _ h ↦ ⟨trivial, h⟩⟩)

end

end

#guard_axioms Fun.At.pre
#guard_axioms Fun.Held.after

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
