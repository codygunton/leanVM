module

public import ProverAsm.Whir.Rec.Zero.BasisJobDef
public import ProverAsm.Whir.Rec.Zero.PatternsJob
import ProverAsm.Model.Whir.StackOpen.LiftEq
import ProverX64V3Clmul.Whir.FoldLanes.Contract
import ProverX64V3Clmul.Whir.BasisTerms.PatFacts
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# What `Terms::lift`'s job reads, at its layout (x86-64)

`basis_objs`, `basis_blks`: the words and the tables that the closure reads are in place at directive 1593, in the frame, in held blocks and in read-only data. `at56`: where they are.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverX64V3Clmul.Whir.Chunks (shuffle TabAt)
open ProverX64V3Clmul.Whir.BasisTerms (BasisTermsAt Dat RingJ datOf ringJ ringObjs ringBlks blks Shape)
open ProverAsm.Model.RingSwitch (splitNLo clampNat)
open ProverAsm.Model.Whir.StackOpen (Ring)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where the job finds its data**: `x` is the rings' buffer, `g` the patterns' weights, `b` the output. -/
def at56 (m0 : MachineData) (d : DataMem) (x g b : BitVec 64) : BasisTermsAt where
  data := fr m0 752
  e := fr m0 288
  cl := fr m0 136
  v := fr m0 960
  base := b
  u := fr m0 3136
  tp := fr m0 1192
  gsv := fr m0 1680
  npp := fr m0 256
  rv := fr m0 1504
  blp := fr m0 336
  pp := pw d (off (fr m0 1192) 48)
  gb := g
  rb := x
  tb i := pw d (off (off (pw d (off (fr m0 1192) 48)) (120 * i)) 48)
  lp i := pw d (off x (176 * i))
  hp i := pw d (off (off x (176 * i)) 24)
  t0 i := pw d (off (off x (176 * i)) 48)
  t1 i := pw d (off (off x (176 * i)) 104)

/-- The read-only data that it reads; the words of the frame besides the chain. -/
def ro56 [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf ".LCPI668_0", 32)]
def fr56 : List (Nat × Nat) := [(136, 8), (3136, 40), (1248, 16), (1688, 16), (256, 8), (1512, 16), (336, 8)]

/-- Words from an address on, in place, each byte in `Loc`. -/
def ObjOk (Loc : BitVec 64 → Prop) (d : DataMem) (o : BitVec 64 × List Nat) : Prop :=
  NoWrap o.1 (8 * o.2.length) ∧ (∀ i < o.2.length, WordAt d (o.1 + BitVec.ofNat 64 (8 * i)) 8 (o.2.getD i 0)) ∧ ∀ q, InRange o.1 (8 * o.2.length) q → Loc q

/-- Bytes from an address on, in place, each in `Loc`. -/
def BlkOk (Loc : BitVec 64 → Prop) (d : DataMem) (b : BitVec 64 × List UInt8) : Prop := NoWrap b.1 b.2.length ∧ BytesAt d b.1 b.2 ∧ ∀ q, InRange b.1 b.2.length q → Loc q

end

public section

theorem splitNLo_eq (v : Nat) : splitNLo v = lowHalf v := by
  unfold splitNLo clampNat lowHalf
  split
  · omega
  · split <;> omega

section
variable {own : List (BitVec 64 × Nat)} {d : DataMem} {Loc : BitVec 64 → Prop} {base x : BitVec 64} {N o v w : Nat}

theorem obj_mono {Loc' : BitVec 64 → Prop} (h : ∀ q, Loc q → Loc' q) {y : BitVec 64 × List Nat} (hy : ObjOk Loc d y) : ObjOk Loc' d y := ⟨hy.1, hy.2.1, fun q hq ↦ h q (hy.2.2 q hq)⟩
theorem blk_mono {Loc' : BitVec 64 → Prop} (h : ∀ q, Loc q → Loc' q) {y : BitVec 64 × List UInt8} (hy : BlkOk Loc d y) : BlkOk Loc' d y := ⟨hy.1, hy.2.1, fun q hq ↦ h q (hy.2.2 q hq)⟩

theorem held_in (h : Held own base N) {q : BitVec 64} (hq : InRange base N q) : InRegions own q := by
  rcases h with h | ⟨b, hb, he, hn⟩
  · rw [h] at hq
    exact absurd hq (Nat.not_lt_zero _)
  · exact ⟨b, hb, by rw [he]; exact Nat.lt_of_lt_of_le hq hn⟩

/-- Two words in a part of a held block. -/
theorem obj_two (hw : NoWrap base N) (hh : Held own base N) (ho : o + 16 ≤ N) (h1 : UsizeAt d (off base o) v) (h2 : UsizeAt d (off base (o + 8)) w) : ObjOk (InRegions own) d (base + BitVec.ofNat 64 o, [v, w]) := by
  refine ⟨ProverX64V3Clmul.Whir.FoldLanes.noWrap_sub hw ho, fun i hi ↦ ?_, fun q hq ↦ held_in hh (part_range ho hq)⟩
  have hi : i < 2 := hi
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl
  · show WordAt d (base + BitVec.ofNat 64 o + 0#64) 8 v
    rw [BitVec.add_zero]
    exact word_off h1
  · show WordAt d (base + BitVec.ofNat 64 o + BitVec.ofNat 64 8) 8 w
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_off h2

/-- The bytes of a `Vec`'s elements. -/
theorem blk_vec {α : Type} {s al : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} (h : VecH own d x s al elem xs) {bs : List UInt8} (hl : bs.length = s * xs.length) (hb : BytesAt d (pw d x) bs) : BlkOk (InRegions own) d (pw d x, bs) := by
  obtain ⟨⟨-, -, -, -, -, hw, -⟩, hh⟩ := h
  exact ⟨by rw [hl]; exact hw, hb, fun q hq ↦ held_in hh (by rw [← hl]; exact hq)⟩

theorem blk_es {xs : List E} (h : VecH own d x 24 8 (EAt d) xs) : BlkOk (InRegions own) d (pw d x, xs.flatMap E.toBytes) :=
  blk_vec h (length_flatMap NativeProver.Transcript.length_toBytes xs) (vecOf_es h.1).2

/-! ## A pattern, a ring -/

/-- **The table of pattern `i`.** -/
theorem pat_ok {T : ProverAsm.Model.Whir.StackOpen.Terms} {tp : BitVec 64} (hT : TermsH own d tp T) {i : Nat} (hi : i < T.patterns.length) (hs : (T.patterns[i]).low.size = 1024) :
    ObjOk (InRegions own) d (pw d (off tp 48) + BitVec.ofNat 64 (120 * i + 56), [(pw d (off (off (pw d (off tp 48)) (120 * i)) 48)).toNat, 128]) ∧
      BlkOk (InRegions own) d (pw d (off (off (pw d (off tp 48)) (120 * i)) 48), planar8 (T.patterns[i]).low) ∧ (pw d (off (off (pw d (off tp 48)) (120 * i)) 48)).toNat % 32 = 0 := by
  obtain ⟨⟨-, -, -, -, -, hw, hp⟩, hh⟩ := id hT.pats
  obtain ⟨-, hl, hb⟩ := hp i hi
  obtain ⟨⟨-, l8, l16, -, l5, -, -⟩, -⟩ := id hl
  rw [List.length_replicate, hs] at l16
  rw [off_off, off_off] at l8 l16
  refine ⟨obj_two hw hh (by omega) l8 l16, blk_vec hl ?_ hb, by omega⟩
  rw [List.length_replicate]
  exact ProverX64V3Clmul.Whir.BasisTerms.planar_length _

/-- **The words and the tables of a ring's entry.** -/
theorem ring_ok {T : ProverAsm.Model.Whir.StackOpen.Terms} {row : Array E} {r : Ring} {rb : BitVec 64} {i n : Nat} (hw : NoWrap rb (176 * n)) (hh : Held own rb (176 * n)) (hi : i < n) (h : EntryH own T row r d (off rb (176 * i))) (hs : (row.extract r.first (r.first + 192)).size = 192)
    {A : BasisTermsAt} (a1 : A.rb = rb) (a2 : A.lp i = pw d (off rb (176 * i))) (a3 : A.hp i = pw d (off (off rb (176 * i)) 24)) (a4 : A.t0 i = pw d (off (off rb (176 * i)) 48)) (a5 : A.t1 i = pw d (off (off rb (176 * i)) 104)) :
    (∀ o ∈ ringObjs A (ringJ T row splitNLo r) i, ObjOk (InRegions own) d o) ∧ ∀ b ∈ ringBlks A (ringJ T row splitNLo r) i, BlkOk (InRegions own) d b := by
  have hsz : r.first + 192 ≤ row.size := by
    rw [Array.size_extract] at hs
    omega
  have x0 : (row.extract r.first (r.first + 192)).extract 0 128 = row.extract r.first (r.first + 128) := by
    rw [Array.extract_extract, Nat.add_zero, Nat.min_eq_left (by omega)]
  have x1 : (row.extract r.first (r.first + 192)).extract 128 192 = row.extract (r.first + 128) (r.first + 192) := by
    rw [Array.extract_extract, Nat.min_eq_left (Nat.le_refl _)]
  have c0 : (row.extract r.first (r.first + 128)).size = 128 := by rw [Array.size_extract]; omega
  have c1 : (row.extract (r.first + 128) (r.first + 192)).size = 64 := by rw [Array.size_extract]; omega
  have lo := h.lo
  have hi' := h.hi
  rw [← splitNLo_eq] at lo hi'
  have f0 := h.fold0
  have f1 := h.fold1
  have w2 : ∀ {o v w : Nat}, o + 16 ≤ 176 → UsizeAt d (off (off rb (176 * i)) o) v → UsizeAt d (off (off rb (176 * i)) (o + 8)) w → ObjOk (InRegions own) d (rb + BitVec.ofNat 64 (176 * i + o), [v, w]) := fun ho h1 h2 ↦ by
    rw [off_off] at h1 h2
    exact obj_two hw hh (by omega) h1 h2
  constructor
  · intro o ho
    unfold ringObjs at ho
    rw [a1, a2, a3, a4, a5] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · exact w2 (by decide) lo.1.2.1 lo.1.2.2.1
    · have e1 := hi'.1.2.1
      have e2 := hi'.1.2.2.1
      rw [off_off (off rb (176 * i))] at e1 e2
      exact w2 (by decide) e1 e2
    · have e1 := f0.tabs.1.2.1
      have e2 := f0.tabs.1.2.2.1
      rw [List.length_replicate, c0] at e2
      rw [off_off (off rb (176 * i))] at e1 e2
      exact w2 (by decide) e1 e2
    · have e1 := f1.tabs.1.2.1
      have e2 := f1.tabs.1.2.2.1
      rw [List.length_replicate, c1] at e2
      rw [off_off (off rb (176 * i))] at e1 e2
      exact w2 (by decide) e1 e2
    · exact w2 (by decide) h.offset h.len
  · intro b hb
    unfold ringBlks at hb
    rw [a2, a3, a4, a5] at hb
    have e0 : (ringJ T row splitNLo r).w.extract 0 128 = row.extract r.first (r.first + 128) := x0
    have e1 : (ringJ T row splitNLo r).w.extract 128 192 = row.extract (r.first + 128) (r.first + 192) := x1
    rw [e0, e1] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact blk_es lo
    · exact blk_es hi'
    · exact blk_vec f0.tabs (by rw [length_lookup, List.length_replicate]) f0.tabsAt
    · exact blk_vec f1.tabs (by rw [length_lookup, List.length_replicate]) f1.tabsAt

end

section
variable [Kraken.Labels] {own ts : List (BitVec 64 × Nat)} {m0 m : MachineData} {T : ProverAsm.Model.Whir.StackOpen.Terms} {row : Array E} {x g b : BitVec 64} {nB : Nat} {Fr : List (Nat × Nat)}

/-- Words of the frame. -/
theorem obj_frame (nw : ∀ o n, o + n ≤ recFrame → NoWrap (fr m0 o) n) {o : Nat} {vs : List Nat} (ho : o + 8 * vs.length ≤ recFrame) (hm : (o, 8 * vs.length) ∈ Fr) (h : FrWords m0 o vs m) : ObjOk (ReadsIn m0 Fr own ts) m.dmem (fr m0 o, vs) :=
  ⟨nw _ _ ho, fun i hi ↦ by rw [← fr_off']; exact h i hi, fun _ hq ↦ .inl ⟨_, hm, hq⟩⟩
where
  fr_off' {m0 : MachineData} {o i : Nat} : fr m0 (o + i) = fr m0 o + BitVec.ofNat 64 i := by unfold fr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **All that the closure reads is in place.** -/
theorem basis_ok (nw : ∀ o n, o + n ≤ recFrame → NoWrap (fr m0 o) n) (hT : TermsH own m.dmem (fr m0 1192) T) (hS : Shape (datOf T row splitNLo) nB) (hw : NoWrap x (176 * T.rings.length)) (hh : Held own x (176 * T.rings.length))
    (hE : ∀ i r, T.rings[i]? = some r → EntryH own T row r m.dmem (off x (176 * i))) (h136 : FrWord m0 136 (frA m0 3136) m) (h3136 : FrWords m0 3136 [frA m0 1192, frA m0 1680, frA m0 256, frA m0 1504, frA m0 336] m)
    (hg : FrWord m0 1688 g.toNat m) (hg' : FrWord m0 1696 (T.patternWeights row).size m) (h256 : FrWord m0 256 T.patterns.length m) (hx : FrWord m0 1512 x.toNat m) (hx' : FrWord m0 1520 T.rings.length m) (h336 : FrWord m0 336 1024 m)
    (hgs : EsAt m.dmem g (T.patternWeights row).toList) (hgh : Held own g (24 * (T.patternWeights row).toList.length)) (htab : TabAt m.dmem ".LCPI668_0" (shuffle ++ shuffle)) (hro : NoWrap (addrOf ".LCPI668_0") 32) :
    (∀ o ∈ objsQ (at56 m0 m.dmem x g b) (datOf T row splitNLo), ObjOk (ReadsIn m0 fr56 own ro56) m.dmem o) ∧ (∀ y ∈ blks (at56 m0 m.dmem x g b) (datOf T row splitNLo), BlkOk (ReadsIn m0 fr56 own ro56) m.dmem y) ∧
      ∀ i < (datOf T row splitNLo).tabs.length, ((at56 m0 m.dmem x g b).tb i).toNat % 32 = 0 := by
  have e1 : (datOf T row splitNLo).tabs.length = T.patterns.length := List.length_map _
  have e2 : (datOf T row splitNLo).rings.length = T.rings.length := List.length_map _
  have e3 : (datOf T row splitNLo).gs.length = (T.patternWeights row).size := Array.length_toList
  have t1 : ∀ {i : Nat} (hi : i < T.patterns.length), (datOf T row splitNLo).tabs.getD i #[] = (T.patterns[i]).low := fun hi ↦ by
    show (T.patterns.map (·.low)).getD _ #[] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have t2 : ∀ {i : Nat} (hi : i < T.rings.length), (datOf T row splitNLo).rings.getD i default = ringJ T row splitNLo (T.rings[i]) := fun hi ↦ by
    show (T.rings.map (ringJ T row splitNLo)).getD _ default = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have P := fun (i : Nat) (hi : i < T.patterns.length) ↦ pat_ok hT hi (by have := hS.tabs i (by rw [e1]; exact hi); rwa [t1 hi] at this)
  have R := fun (i : Nat) (hi : i < T.rings.length) ↦ ring_ok (A := at56 m0 m.dmem x g b) hw hh hi (hE i _ (List.getElem?_eq_getElem hi))
    ((hS.rings (ringJ T row splitNLo (T.rings[i])) (List.mem_map_of_mem (List.getElem_mem hi))).w) rfl rfl rfl rfl rfl
  have up : ∀ q, InRegions own q → ReadsIn m0 fr56 own ro56 q := fun q h ↦ .inr (.inl h)
  have two : ∀ {o v w : Nat}, FrWord m0 o v m → FrWord m0 (o + 8) w m → FrWords m0 o [v, w] m := fun h1 h2 i hi ↦ by
    have hi : i < 2 := hi
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl
    · exact h1
    · exact h2
  have one : ∀ {o v : Nat}, FrWord m0 o v m → FrWords m0 o [v] m := fun h1 i hi ↦ by
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact h1
  refine ⟨fun o ho ↦ ?_, fun y hy ↦ ?_, fun i hi ↦ (P i (by rw [← e1]; exact hi)).2.2⟩
  · unfold objsQ at ho
    rw [e1, e2, e3] at ho
    rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact obj_frame nw (o := 136) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) (one h136)
        · exact obj_frame nw (o := 3136) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) h3136
        · have h := obj_frame (own := own) (ts := ro56) (Fr := fr56) nw (o := 1248) (vs := [(pw m.dmem (off (fr m0 1192) 48)).toNat, T.patterns.length]) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) (two (tword hT 1).1 (tword hT 1).2)
          rwa [show fr m0 1248 = (at56 m0 m.dmem x g b).tp + BitVec.ofNat 64 56 from fr_off 1192 56] at h
        · have h := obj_frame (own := own) (ts := ro56) (Fr := fr56) nw (o := 1688) (vs := [g.toNat, (T.patternWeights row).size]) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) (two hg hg')
          rwa [show fr m0 1688 = (at56 m0 m.dmem x g b).gsv + BitVec.ofNat 64 8 from fr_off 1680 8] at h
        · exact obj_frame nw (o := 256) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) (one h256)
        · have h := obj_frame (own := own) (ts := ro56) (Fr := fr56) nw (o := 1512) (vs := [x.toNat, T.rings.length]) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) (two hx hx')
          rwa [show fr m0 1512 = (at56 m0 m.dmem x g b).rv + BitVec.ofNat 64 8 from fr_off 1504 8] at h
        · exact obj_frame nw (o := 336) (Nat.le_of_ble_eq_true rfl) (by simp [fr56]) (one h336)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
        exact obj_mono up (P i (List.mem_range.mp hi)).1
    · obtain ⟨i, hi, ho⟩ := List.mem_flatMap.mp ho
      have hi := List.mem_range.mp hi
      rw [t2 hi] at ho
      exact obj_mono up ((R i hi).1 o ho)
  · unfold blks at hy
    rw [e1, e2] at hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨hro, htab.1, fun q hq ↦ .inr (.inr ⟨_, List.mem_cons_self, hq⟩)⟩
        · refine ⟨?_, hgs.2, fun q hq ↦ up q (held_in hgh ?_)⟩
          · have := hgs.1
            rwa [← length_flatMap NativeProver.Transcript.length_toBytes] at this
          · rw [← length_flatMap NativeProver.Transcript.length_toBytes]
            exact hq
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have hi := List.mem_range.mp hi
        rw [t1 hi]
        exact blk_mono up (P i hi).2.1
    · obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp hy
      have hi := List.mem_range.mp hi
      rw [t2 hi] at hy
      exact blk_mono up ((R i hi).2 y hy)
where
  tword {own : List (BitVec 64 × Nat)} {m0 m : MachineData} {T : ProverAsm.Model.Whir.StackOpen.Terms} (hT : TermsH own m.dmem (fr m0 1192) T) (_ : Nat) : FrWord m0 1248 (pw m.dmem (off (fr m0 1192) 48)).toNat m ∧ FrWord m0 1256 T.patterns.length m := by
    obtain ⟨-, -, w3, w4, -, -⟩ := terms_src hT
    exact ⟨by unfold FrWord; rw [show fr m0 1248 = fr m0 1192 + 56#64 from fr_off 1192 56]; exact w3, by unfold FrWord; rw [show fr m0 1256 = fr m0 1192 + 64#64 from fr_off 1192 64]; exact w4⟩

end

#guard_axioms basis_ok

end

end ProverAsm.Whir.Rec.Zero
