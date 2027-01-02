module

public import ProverAsm.Whir.Rec.Kit.Objects
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The clauses of the cuts in a later memory

A stretch goes from the memory `m` to `m'`. `own` are the held blocks before; `mid` are those of them that the stretch keeps, their bytes the same; `own'` are the held blocks after, `mid` among them. The
frame is the same outside the ranges `L`. `Stays ps`: the held blocks at the addresses `ps` are kept. Then each clause of a cut, whose words `L` is clear of and whose buffers stay, holds after.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The held blocks at the addresses `ps` are kept. -/
def Stays (own mid : List (BitVec 64 × Nat)) (ps : List (BitVec 64)) : Prop := ∀ b ∈ own, b.1 ∈ ps → b ∈ mid

/-- The offsets of the words that no code writes after the setup. -/
def fixedOffs : List Nat :=
  [368, 536, 672, 680, 728, 736, 832, 920, 928, 2016, 2024, 2032, 2040, 2048, 2056, 2584, 2592, 2600, 2608, 2624, 2632, 2640, 280, 2072, 2080, 2616, 2648, 7824,
    2976, 3008, 3040, 3072, 2984, 3016, 3048, 3080, 2992, 3024, 3056, 3088, 3000, 3032, 3064, 3096] ++ recWitnessWords.map (·.1)

end

public section

theorem Stays.sub {own mid : List (BitVec 64 × Nat)} {ps ps' : List (BitVec 64)} (h : Stays own mid ps) (hs : ∀ p ∈ ps', p ∈ ps) : Stays own mid ps' := fun b hb hp ↦ h b hb (hs _ hp)

theorem fixed_offs (a : RecArgs) : ∀ o, o ∈ (recFixed a).map (·.1) ∨ o ∈ recWitnessWords.map (·.1) → o ∈ fixedOffs := fun o h ↦ by
  rcases h with h | h
  · refine List.mem_append_left _ ?_
    have e : (recFixed a).map (·.1) = [368, 536, 672, 680, 728, 736, 832, 920, 928, 2016, 2024, 2032, 2040, 2048, 2056, 2584, 2592, 2600, 2608, 2624, 2632, 2640, 280, 2072, 2080, 2616, 2648, 7824,
      2976, 3008, 3040, 3072, 2984, 3016, 3048, 3080, 2992, 3024, 3056, 3088, 3000, 3032, 3064, 3096] := rfl
    exact e ▸ h
  · exact List.mem_append_right _ h

section
variable {m0 m m' : MachineData} {L : List (Nat × Nat)} {own mid own' : List (BitVec 64 × Nat)} {a : RecArgs}

/-- The words that no code writes. -/
theorem fixed_keep {N : Nat} (hf : FrSame m0 recFrame N L m.dmem m'.dmem) (h : RecFixed a m0 m) (hr : rspOf m' = rspOf m) (hc : (fixedOffs.all fun o ↦ clear L o) = true) (hN : 7832 ≤ N) :
    RecFixed a m0 m' := by
  refine h.mono hr fun o v ho hw ↦ ?_
  have hm := fixed_offs a o ho
  have hb : ∀ o ∈ fixedOffs, o + 8 ≤ 7832 := by decide
  rw [h.rsp] at hw ⊢
  exact hf.word (List.all_eq_true.mp hc o hm) (Nat.le_trans (hb o hm) hN) hw

variable {N : Nat} (hf : FrSame m0 recFrame N L m.dmem m'.dmem) (hs : OwnSame mid m.dmem m'.dmem) (hsub : ∀ b ∈ mid, b ∈ own')
include hf

theorem buf_mem {c : Nat} {p : BitVec 64} {n : Nat} (hn : 0 < n) (h : VecAt m.dmem (fr m0 c) p n) : p ∈ frBuf m0 c (c + 8) m := by
  unfold frBuf
  rw [fr_off, bufAt_vec hn h]
  exact List.mem_singleton.mpr rfl

include hs hsub

/-- A `Vec<F192>` of the frame. -/
theorem vec_keep {o : Nat} {xs : List E} (h : VecHeld own m.dmem (fr m0 o) xs) (hc : clear L o 24 = true) (ho : o + 24 ≤ N) (hst : Stays own mid (frBuf m0 o (o + 8) m)) :
    VecHeld own' m'.dmem (fr m0 o) xs := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
  have h3 : Held mid p (24 * xs.length) := h3.mono fun b hb hn he ↦ hst b hb (he ▸ buf_mem hf (by omega) h1)
  exact ⟨p, ⟨(hf.fr hc ho).vec h1, (Eqs.ofOwn hs h3).es h2⟩, h3.mono fun b hb _ _ ↦ hsub b hb⟩

/-- A level's tables. -/
theorem tables_keep {s : LevelState} (h : TablesHeld own m0 s m) (hw : ∃ c, c ≠ 0 ∧ FrWord m0 184 c m) (hc : (clear L 496 24 && clear L 688 24 && clear L 464) = true) (hN : 712 ≤ N)
    (hst : Stays own mid (levelBufs m0 m)) : TablesHeld own' m0 s m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨h1, h2, p, h3, h4, h5⟩ := h
  obtain ⟨c, hc0, hw⟩ := hw
  have hp : p ∈ levelBufs m0 m := by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    unfold frBuf bufAt
    rw [hw.2, ite_eq_right hc0, h3.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact List.mem_singleton.mpr rfl
  have h5 : Held mid p (24 * s.w.size) := h5.mono fun b hb _ he ↦ hst b hb (he ▸ hp)
  exact ⟨vec_keep hf hs hsub h1 hc.1.1 (by omega) (hst.sub fun p hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)),
    vec_keep hf hs hsub h2 hc.1.2 (by omega) (hst.sub fun p hp ↦ List.mem_append_right _ hp), p, hf.word hc.2 (by omega) h3,
    (Eqs.ofOwn hs (by rw [Array.length_toList]; exact h5)).es h4, h5.mono fun b hb _ _ ↦ hsub b hb⟩

/-- A later commitment. -/
theorem commitment_keep {o : Nat} {b : DataBufs} {poly : Array E} {cols : Nat} {level : Whir.Level} (h : CommitmentHeld own (fr m0 o) b poly cols level m) (hN : 0 < cols + level.logInvRate)
    (hc : clear L o 160 = true) (ho : o + 160 ≤ N) (hst : Stays own mid (laterBufs m0 o m)) : CommitmentHeld own' (fr m0 o) b poly cols level m' := by
  obtain ⟨cw, hcw, hb, -⟩ := h.regs hN
  have h1 : CommitmentHeld mid (fr m0 o) b poly cols level m := Eqs.commitment (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) h fun x hx hm ↦ hst x hx (by rw [hb]; rw [hcw] at hm; exact hm)
  exact (hf.fr hc ho).commitment hs h1 fun x hx _ ↦ hsub x hx

/-- The queries. -/
theorem queries_keep {o : Nat} {qs : List Nat} (h : QueriesHeld own (fr m0 o) qs m) (hc : clear L o 24 = true) (ho : o + 24 ≤ N) (hst : Stays own mid (frBuf m0 o (o + 8) m)) :
    QueriesHeld own' (fr m0 o) qs m' := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
  have h3 : Held mid p (8 * qs.length) := h3.mono fun b hb hn he ↦ hst b hb (he ▸ buf_mem hf (by omega) h1)
  exact ⟨p, ⟨(hf.fr hc ho).vec h1, (Eqs.ofOwn hs h3).usizes h2⟩, h3.mono fun b hb _ _ ↦ hsub b hb⟩

/-- What a level keeps from its queries to its glue. -/
theorem queried_keep {s : LevelState} {z : List E} {qs : List Nat} {lam : E} {next : Whir.Level} (h : QueriedHeld own m0 s z qs lam next m) (hN : 0 < s.mu - next.fold + next.logInvRate)
    (hc : (clear L 1856 24 && clear L 2656 24 && clear L 2152 24 && clear L 2104 24 && clear L 2688 160) = true) (ho : 2848 ≤ N)
    (hst : Stays own mid (freshBufs m0 m ++ queryBufs m0 m)) : QueriedHeld own' m0 s z qs lam next m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨h1, h2, h3, h4, b, h5⟩ := h
  refine ⟨queries_keep hf hs hsub h1 c1 (by omega) (hst.sub fun p hp ↦ List.mem_append_right _ (List.mem_append_left _ hp)),
    (hf.fr c2 (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes lam)) h2, vec_keep hf hs hsub h3 c3 (by omega) (hst.sub fun p hp ↦ List.mem_append_right _ (List.mem_append_right _ hp)),
    vec_keep hf hs hsub h4 c4 (by omega) (hst.sub fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)), b,
    commitment_keep hf hs hsub h5 hN c5 (by omega) (hst.sub fun p hp ↦ List.mem_append_left _ (List.mem_append_right _ hp))⟩

/-- The commitment that a later level opens. -/
theorem opened_keep {i n : Nat} {level : Whir.Level} {before : LevelState} (h : RecOpened a m0 own i level before n m) (hi : i ≠ 0) (hN : 0 < before.mu - level.fold + level.logInvRate)
    (hc : (clear L 72 && clear L 448 && clear L 664 && clear L 560 && clear L 1680 176) = true) (ho : 1856 ≤ N) (hst : Stays own mid (laterBufs m0 1680 m)) :
    RecOpened a m0 own' i level before n m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have sub : ∀ {o n : Nat}, 1680 ≤ o → o + n ≤ 1856 → clear L o n = true := fun h1 h2 ↦ List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp c5 r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
    omega
  have hm := h.msg
  rw [ite_eq_right (fun hx ↦ hi hx.1)] at hm
  have hh := h.held
  unfold OpenedHeld at hh
  rw [ite_eq_right hi] at hh
  obtain ⟨b, hh⟩ := hh
  refine ⟨?_, hf.frWord h.tag c1 (by omega), ?_, fun _ ↦ ⟨hf.frWord (h.rows hi).1 (sub (by omega) (by omega)) (by omega), hf.frWord (h.rows hi).2 (sub (by omega) (by omega)) (by omega)⟩⟩
  · unfold OpenedHeld
    rw [ite_eq_right hi]
    exact ⟨b, commitment_keep hf hs hsub hh hN (sub (by omega) (by omega)) (by omega) hst⟩
  · rw [ite_eq_right (fun hx ↦ hi hx.1)]
    exact ⟨hf.frWord hm.1 c2 (by omega), hf.frWord hm.2.1 c3 (by omega), hf.frWord hm.2.2 c4 (by omega)⟩

omit hs hsub in
/-- The sizes. -/
theorem sizes_keep {i : Nat} {level : Whir.Level} {s : LevelState} (h : RecSizes m0 i level s m) (hc : (clear L 88 && clear L 160 && clear L 720 && clear L 656 && clear L 2576) = true) (ho : 2584 ≤ N) :
    RecSizes m0 i level s m' := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨hf.frWord h.size hc.1.1.1.1 (by omega), hf.frWord h.log hc.1.1.1.2 (by omega), hf.frWord h.lz hc.1.1.2 (by omega), hf.frWord h.domain hc.1.2 (by omega), hf.frWord h.next hc.2 (by omega)⟩

end

/-! ## The names of the held blocks -/

section
variable {S : Nat} {m0 : MachineData} {σ' : RtState} {own : List (BitVec 64 × Nat)} {d : DataMem}

/-- Two held blocks at one address are one. -/
theorem own_inj (h : OwnOk S m0 σ' own) (hl : LiveApart σ' d) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (he : b.1 = b'.1) : b = b' :=
  live_eq hl (h.live b hb) (h.live b' hb') (inRange_self (hl.2.2 b (h.live b hb)).2.2.2.2.1) (he ▸ inRange_self (hl.2.2 b' (h.live b' hb')).2.2.2.2.1)

/-- The held blocks differ from each other. -/
theorem own_nodup (h : OwnOk S m0 σ' own) (hl : LiveApart σ' d) : own.Nodup := by
  refine h.apart.imp_of_mem fun {b b'} hb _ ha he ↦ ?_
  subst he
  have := (hl.2.2 b (h.live b hb)).2.2.2.2.1
  unfold Apart at ha
  omega

/-- The blocks that addresses name. -/
theorem exists_blocks {ps : List (BitVec 64)} (h : ∀ p ∈ ps, ∃ n, (p, n) ∈ own) : ∃ bs : List (BitVec 64 × Nat), bs.map (·.1) = ps ∧ ∀ b ∈ bs, b ∈ own := by
  induction ps with
  | nil => exact ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons p ps ih =>
    obtain ⟨bs, h1, h2⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    obtain ⟨n, hn⟩ := h p List.mem_cons_self
    exact ⟨(p, n) :: bs, by rw [List.map_cons, h1], fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ hn) (h2 b)⟩

theorem map_nodup (h : OwnOk S m0 σ' own) (hl : LiveApart σ' d) {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, b ∈ own) (hn : bs.Nodup) : (bs.map (·.1)).Nodup :=
  List.pairwise_map.mpr (hn.imp_of_mem fun {_ _} h1 h2 hne he ↦ hne (own_inj h hl (hb _ h1) (hb _ h2) he))

end

end

end ProverAsm.Whir.Rec.Kit
