module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Ends

/-!
# `next` (x86-64): a call of a function that allocates

- `call_pre`: at a call from the frame's base, the callee's entry (`FnPre`) and its place in the caller's walk.
- `call_after`: at its return, the blocks, and the bytes that the caller knows.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy bucketAt)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

/-! ## One block at most -/

theorem vec_one (h : VecHdr) : (∀ b ∈ h.block 24, ∀ b' ∈ h.block 24, b = b') ∧ ∀ R : Region → Region → Prop, (h.block 24).Pairwise R := by
  unfold VecHdr.block
  split <;> simp

theorem tbl_one (ctrl : BitVec 64) (m : Nat) : (∀ b ∈ HashTable.block 24 ctrl m, ∀ b' ∈ HashTable.block 24 ctrl m, b = b') ∧
    ∀ R : Region → Region → Prop, (HashTable.block 24 ctrl m).Pairwise R := by
  unfold HashTable.block
  split <;> simp

section
variable [Host] {c : NC} {k : Nat} {cur cs cs' rest : List Region} {g : Nat → BitVec 64} {st : MachineState} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat}
  {tm : String → Option Nat} {d1 : MachineData} {W' : BitVec 64 → Prop} {d2 : DataMem}

omit [Host] in
/-- Blocks apart have no common byte. -/
theorem apart_words [Kraken.Labels] {d : DataMem} (hc : c.x.Cur (cs ++ rest) d) (hap : (cs ++ rest).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    {q : BitVec 64} (h : InWords cs q) : ¬ InWords rest q := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := h
  have hap := (List.pairwise_append.mp hap).2.2 a ha b hb
  have n1 := (hc a (List.mem_append_left _ ha)).2.1
  have n2 := (hc b (List.mem_append_right _ hb)).2.1
  unfold NoWrap at n1 n2
  unfold Apart at hap
  rw [inRange_iff n1] at ha'
  rw [inRange_iff n2] at hb'
  omega

omit [Host] in
/-- What the caller reads with the blocks `rest`. -/
theorem rd_split [Kraken.Labels] {q : BitVec 64} (h : AllocRd (c.S + frameSize) c.R c.W c.m0 rest q) : c.x.Own q ∨ InWords rest q := by
  rcases h with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inr h

omit [Host] in
/-- **What `next` only reads is no byte that it writes**, nor its stack's. -/
theorem rd_off [Kraken.Labels] (he : c.Entry) {q : BitVec 64} (h : c.R q ∨ HeapGot q) :
    c.x.Own q ∧ ¬ c.W q ∧ ¬ scratchRet c.m0 (c.S + frameSize) q := by
  rcases h with h | h
  · exact ⟨.inl h, fun hw ↦ (he.fn.sep q hw).1 h, (he.fn.own q (.inl h)).2⟩
  · obtain ⟨l, hl, hne, hin⟩ := id h
    refine ⟨.inr (.inr (.inr (.inl h))), fun hw ↦ ?_, (he.fn.got l hl hne).2.2 q hin⟩
    obtain ⟨i, hi, rfl⟩ := at_off hin
    refine (he.fn.sep _ hw).2 l hl i hi ?_
    unfold InRange
    rw [BitVec.sub_self]
    decide

/-- **At a call**, from the frame's base: the callee's entry, and its place in the walk. -/
theorem call_pre (he : c.Entry) (hA : c.x.At k cur A P g st) (hst : St c cur d1.dmem hn vn ctrl t tm) (hk1 : Kept st.data.dmem d1.dmem)
    (hsp : rspOf d1 = c.base) (hdf : d1.df = false) (hW : ∀ q, W' q → c.W q) (hp : cur.Perm (cs ++ rest))
    (h1 : ∀ b ∈ cs, ∀ b' ∈ cs, b = b') : FnPre c.S c.R W' cs d1 ∧ CallIn (c.S + frameSize) c.R c.W c.m0 rest c.S c.R W' d1 ∧
      ∀ q, InWords cs q → ¬ AllocRd (c.S + frameSize) c.R c.W c.m0 rest q := by
  obtain ⟨hso, hsr⟩ := (NC.ok he).stack hsp (show 0 < frameSize by decide) fun q hq hmq ↦ hk1 _ (hA.mapped hq hmq)
  have hc : c.x.Cur (cs ++ rest) d1.dmem := hst.held.own.perm hp
  have hap : (cs ++ rest).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (hp.pairwise_iff fun h ↦ h.symm).mp hst.held.apart
  have hown : ∀ {q}, AllocRd c.S c.R W' d1 [] q → c.x.Own q := fun h ↦ by
    rcases h with h | h | h | h | ⟨b, h, -⟩
    · exact .inl h
    · exact .inr (.inl (hW _ h))
    · exact .inr (.inr (.inl (hsr _ h)))
    · exact .inr (.inr (.inr (.inl h)))
    · cases h
  refine ⟨⟨hso, ?_, hdf, fun l hl hne ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ he.fn.sep q (hW q hq), ⟨fun b hb ↦ ?_, fun b hb b' hb' hne ↦
    absurd (h1 b hb b' hb') hne⟩⟩, ⟨fun _ h ↦ h, fun q hq ↦ .inl (hW q hq), hsr⟩, fun q hq hr ↦ ?_⟩
  · obtain ⟨r1, r2, -, r4⟩ := (NC.ok he).rsp
    have r1 : c.S + 144 ≤ (rspOf c.m0).toNat := r1
    have r4 : c.base.toNat = (rspOf c.m0).toNat - 144 := r4
    have hal : (rspOf c.m0).toNat % 16 = 8 := he.fn.align
    rw [hsp, r4]
    omega
  · obtain ⟨g1, g2, g3⟩ := he.fn.got l hl hne
    exact ⟨word_agree g1 fun q hq ↦ hst.reads q (.inr ⟨l, hl, hne, hq⟩), g2, fun q hq h ↦ g3 q hq (hsr q h)⟩
  · have hq' : c.R q ∨ c.W q := hq.imp_right (hW q)
    exact ⟨hk1 q (hA.mapped (hq'.imp_right .inl) (he.fn.own q hq').1), fun h ↦ (he.fn.own q hq').2 (hsr q h)⟩
  · have hb' : b ∈ cur := hp.mem_iff.mpr (List.mem_append_left _ hb)
    obtain ⟨p1, p2, p3⟩ := hst.held.pos b hb'
    obtain ⟨o1, o2, o3⟩ := hst.held.own b hb'
    exact ⟨p1, p2, o1, o2, p3, fun q hq h ↦ o3 q hq (hown h)⟩
  · rcases rd_split hr with hr | hr
    · obtain ⟨b, hb, hq⟩ := hq
      exact (hc b (List.mem_append_left _ hb)).2.2 q hq hr
    · exact apart_words hc hap hq hr

omit [Host] in
/-- **At the return of the callee**, which leaves the blocks `cs'`. -/
theorem call_after [Kraken.Labels] (he : c.Entry) (hheld : Held c cur d1.dmem) (hp : cur.Perm (cs ++ rest))
    (hsr : ∀ q, scratchRet d1 c.S q → scratchRet c.m0 (c.S + frameSize) q) (hW : ∀ q, W' q → c.W q)
    (hf : Framed (c.S + frameSize) c.R c.W c.m0 rest c.S W' d1 d1.dmem cs' d2) (hb : BlocksIn d2 cs')
    (h1 : cs'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : Held c (cs' ++ rest) d2 ∧
      (∀ q, c.R q ∨ HeapGot q → d2.get? q = d1.dmem.get? q) ∧ (∀ q, c.W q → ¬ W' q → d2.get? q = d1.dmem.get? q) ∧
      ∀ q, InWords rest q → d2.get? q = d1.dmem.get? q := by
  have hc : c.x.Cur (cs ++ rest) d1.dmem := hheld.own.perm hp
  have hap : (cs ++ rest).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (hp.pairwise_iff fun h ↦ h.symm).mp hheld.apart
  have hrest : ∀ {q}, InWords rest q → ¬ c.x.Own q := fun ⟨b, hb, hq⟩ ↦ (hc b (List.mem_append_right _ hb)).2.2 _ hq
  have hin : ∀ {q}, InWords rest q → AllocRd (c.S + frameSize) c.R c.W c.m0 rest q := fun h ↦ .inr (.inr (.inr (.inr h)))
  refine ⟨⟨fun b hb' ↦ ?_, fun b hb' ↦ ?_, List.pairwise_append.mpr ⟨h1, (List.pairwise_append.mp hap).2.1, fun b hb1 b' hb2 ↦ ?_⟩⟩,
    fun q hq ↦ ?_, fun q hq hw ↦ ?_, fun q hq ↦ ?_⟩
  · rcases List.mem_append.mp hb' with hb1 | hb1
    · obtain ⟨-, -, b3, b4, -⟩ := hb b hb1
      exact ⟨b3, b4, fun q hq ho ↦ hf.off q ⟨b, hb1, hq⟩ (AllocRd.nil ho)⟩
    · obtain ⟨o1, o2, o3⟩ := hc b (List.mem_append_right _ hb1)
      exact ⟨fun i hi ↦ hf.mapped _ (hin ⟨b, hb1, inRange_base_add hi⟩) (o1 i hi), o2, o3⟩
  · rcases List.mem_append.mp hb' with hb1 | hb1
    · obtain ⟨b1, b2, -, -, b5⟩ := hb b hb1
      exact ⟨b1, b2, b5⟩
    · exact hheld.pos b (hp.mem_iff.mpr (List.mem_append_right _ hb1))
  · refine Classical.byContradiction fun hn ↦ ?_
    obtain ⟨-, b2, -, b4, -⟩ := hb b hb1
    obtain ⟨-, p2, -⟩ := hheld.pos b' (hp.mem_iff.mpr (List.mem_append_right _ hb2))
    obtain ⟨-, o2, -⟩ := hc b' (List.mem_append_right _ hb2)
    obtain ⟨a, h2, h3⟩ := common_of_not_apart b2 p2 hn
    exact hf.off a ⟨b, hb1, (inRange_iff b4).mpr h2⟩ (hin ⟨b', hb2, (inRange_iff o2).mpr h3⟩)
  · obtain ⟨r1, r2, r3⟩ := rd_off he hq
    exact hf.same q (AllocRd.nil r1) (fun h ↦ r2 (hW q h)) fun h ↦ r3 (hsr q h)
  · exact hf.same q (.inr (.inl hq)) hw fun h ↦ (he.fn.own q (.inr hq)).2 (hsr q h)
  · exact hf.same q (hin hq) (fun h ↦ hrest hq (.inr (.inl (hW q h)))) fun h ↦ hrest hq (.inr (.inr (.inl (hsr q h))))

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
