module

public import ProverAsm.Bus.X64.Sort.MainB.Fn
public import ProverAsm.Contract.Sort.Hole
import ProverAsm.Heavy

/-!
# `driftsort_main<&LeafBlock>` from the placed code: it returns and leaves the hole alone

With the five functions placed on the host (`Callees`, and `driftsort_main`'s own code), `memcpy`'s contract at `Sm` bytes of stack and `7512` bytes more, `driftsort_main` returns from every state that `SortPre` and `OffsetsAt` admit, for at most 256 pointers: they are then stably sorted
by their blocks' `offset`s (`driftsort_closed`), and the runtime's hole is as it was.
-/

namespace ProverAsm.Bus.X64.Sort.MainB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Sort
open ProverAsm.Runtime.LibcWitness (LiveApart.kept gotSlots_post)

public section

/-- Eight bytes of which none is in an area are beside it. -/
theorem beside {a b : BitVec 64} {c : Nat} (hc : 0 < c) (ha : a.toNat + c ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : ∀ i < 8, ¬InRange a c (b + BitVec.ofNat 64 i)) : a.toNat + c ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat := by
  refine Classical.byContradiction fun hn ↦ ?_
  have e : ∀ i < 8, (b + BitVec.ofNat 64 i).toNat = b.toNat + i := fun i hi ↦ toNat_add_ofNat _ _ (by omega)
  refine h (a.toNat - b.toNat) (by omega) ((inRange_iff ha).mpr ?_)
  rw [e _ (by omega)]; omega

variable [Host] {rt : Runtime} {S Sm n1 : Nat}

set_option maxHeartbeats 4000000 in
/-- **`driftsort_main<&LeafBlock>` returns**, the pointers stably sorted by their blocks' `offset`s and the hole left alone. -/
theorem driftsort_closed (hc : Callees) (hp : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockVec3.code k) (hcp : MemcpySpec rt Sm) (hS : Sm + 7512 ≤ S) (hn1 : n1 ≤ 256) : BlocksHoleSpec driftsortBlocksLabel rt S 21 n1 := by
  obtain ⟨k, hp⟩ := hp
  intro σ ps key m ⟨⟨⟨⟨s1, s2, s3⟩, hinv, hla, hscr, hgot, hgs⟩, hel, hlen, h21, hw1, hw2, hreg, hdf, hal⟩, hn, hinc, hoff⟩
  obtain ⟨⟨⟨hv1, hv2⟩, hown, hga⟩, -⟩ := And.imp_left (fun h ↦ h _ List.mem_cons_self) hreg
  have hmem : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨hgw, hgn, hgo⟩ := hgot.1 _ hmem
  have eS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := sub_nat s1
  have eg : gotAddr "memcpy" = (Kraken.label! "memcpy@GOTPCREL").toBitVec := rfl
  dsimp only at hv1 hv2 hown hga
  unfold NoWrap at hgn
  have hgu : UsizeAt m.dmem (gotAddr "memcpy") (Kraken.label! "memcpy").toBitVec.toNat := ProverAsm.Bus.X64.usizeAt_of_wordAt hgw (BitVec.isLt _)
  have hgb : ∀ i < 8, m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = some (byteOf (Kraken.label! "memcpy").toBitVec i) := fun i hi ↦ by
    have := ProverAsm.Bus.X64.bytes_of_usizeAt hgu i hi
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hs : ∀ p : BitVec 64, (rspOf m).toNat - S ≤ p.toNat → p.toNat < (rspOf m).toNat + 8 → scratchRet m S p := fun p h1 h2 ↦ (inRange_iff (by omega)).mpr (by omega)
  have pw : ∀ p ∈ ps, p < 2 ^ 64 := fun p hp ↦ by obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp; rw [← e]; exact (hel i hi).1
  have wv : ∀ i (h : i < ps.length), Cells.word m.dmem (reg m .rdi + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ps[i] := fun i h ↦ word_of (ProverAsm.Bus.X64.bytes_of_usizeAt (hel i h))
  have ew : ((List.range ps.length).map fun i ↦ Cells.word m.dmem (reg m .rdi + BitVec.ofNat 64 (8 * i))) = ps.map (BitVec.ofNat 64) :=
    List.ext_getElem (by simp) fun i h1 h2 ↦ by rw [List.getElem_map, List.getElem_map, List.getElem_range]; exact wv i (by simpa using h2)
  have hkey : ∀ p ∈ ps, keyOf m.dmem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (key p) ∧ key p < 2 ^ 64 := fun p hp ↦ ⟨word_of (ProverAsm.Bus.X64.bytes_of_usizeAt (hoff p hp).1), (hoff p hp).1.1⟩
  have tn : ∀ p, p < 2 ^ 64 → (BitVec.ofNat 64 p).toNat = p := fun p h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have pl : Place S (rspOf m) (reg m .rdi) (gotAddr "memcpy") ps.length (ps.map (BitVec.ofNat 64)) := by
    refine ⟨s1, s2, hal, hw1, ?_, hgn, ?_, ?_, fun x hx ↦ ?_⟩
    · unfold Apart at hv2; omega
    · have := beside (a := rspOf m - BitVec.ofNat 64 S) (c := S + 8) (by omega) (by omega) hgn (hgs _ hmem)
      omega
    · exact beside (by omega) (by omega) hgn (hga _ hmem)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨-, h1, h2⟩ := hoff p hp
      have h3 := (h1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have h4 := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
      have h5 : (off (BitVec.ofNat 64 p) 32).toNat + 8 ≤ 2 ^ 64 := h3.1
      have h6 : (off (BitVec.ofNat 64 p) 32).toNat + 8 ≤ (rspOf m - BitVec.ofNat 64 S).toNat ∨ (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ (off (BitVec.ofNat 64 p) 32).toNat := h3.2
      refine ⟨h5, ?_, h4⟩
      show (off (BitVec.ofNat 64 p) 32).toNat + 8 ≤ _ ∨ _ ≤ (off (BitVec.ofNat 64 p) 32).toNat
      omega
  have hvm := ElemsAt.mapped usizeAt_mapped hel
  -- the bytes that the sort may write
  have inW : ∀ p, (mZ S (rspOf m) (reg m .rdi) (gotAddr "memcpy") ps.length).W p → InRange (reg m .rdi) (8 * ps.length) p ∨ scratchRet m S p := fun p h ↦ by
    rcases h with h | h | h
    · exact .inl h
    · exact absurd (show (p - 0#64).toNat < 8 * 0 from h) (Nat.not_lt_zero _)
    · exact .inr (hs p h.1 h.2)
  have hdata : rt.DataOk (mZ S (rspOf m) (reg m .rdi) (gotAddr "memcpy") ps.length).W m.dmem := .of_inv hinv fun p h ↦ by
    rcases inW p h with h | h
    · obtain ⟨i, hi, rfl⟩ := InRange.offset h; exact hown i hi
    · exact hscr p h
  have inc : (ps.map (BitVec.ofNat 64)).Pairwise fun x y ↦ x.toNat < y.toNat := by
    rw [List.pairwise_map]
    exact hinc.imp_of_mem fun {a b} ha hb h ↦ by rw [tn a (pw a ha), tn b (pw b hb)]; exact h
  refine (main_at (S := S) (Sd := Sm + 3368) hp (drift_at hc hcp (Nat.le_refl _)) (by omega) ⟨h21, by omega⟩ pl eg (BitVec.eq_of_toNat_eq (by rw [hlen, tn _ (by omega)])) hdf
    (fun p h1 h2 ↦ mapped_of_scratchRet ⟨s1, s2, s3⟩ (hs p h1 h2)) hvm (fun i hi ↦ by rw [hgb i hi]; rfl) (word_of hgb)
    (fun x hx i hi ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact usizeAt_mapped _ _ _ (hoff p hp).1 i hi) hdata (fun i hi ↦ by rw [wv i hi]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    (by rw [ew]; exact inc.imp (S := Ord (keyOf m.dmem)) fun h _ ↦ h)).mono fun st ⟨h1, D, hD, hra, h2, h3, h4, h5⟩ ↦ ?_
  rw [ew] at h4
  -- the bytes that it changed
  have same : ∀ p, ¬(InRange (reg m .rdi) (8 * ps.length) p ∨ scratch m S p) → st.data.dmem.get? p = m.dmem.get? p := fun p h ↦ by
    by_cases hr : InRange (rspOf m) 8 p
    · obtain ⟨i, hi, rfl⟩ := InRange.offset hr; exact hra i hi
    · refine hD.same p fun hw ↦ ?_
      rcases inW p hw with hw | hw
      · exact h (.inl hw)
      · have hw := (inRange_iff (by omega)).mp hw
        refine hr ((inRange_iff s2).mpr ?_)
        have : ¬scratch m S p := fun hs ↦ h (.inr hs)
        unfold scratch at this
        rw [inRange_iff (by omega)] at this
        omega
  have hk : Kept m.dmem st.data.dmem := fun p hp ↦ hD.kept p hp
  have hso : SameOutside m.dmem st.data.dmem fun p ↦ σ.own p ∨ scratch m S p ∨ InRange (reg m .rdi) (8 * ps.length) p ∨ (m.dmem.get? p).isNone := fun p hp ↦ same p fun h ↦ hp (h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h))
  have hl : (seg D.M .v 0 ps.length).length = ps.length := by simp [seg]
  have hel' : ElemsAt UsizeAt 8 st.data.dmem (reg m .rdi) ((seg D.M .v 0 ps.length).map BitVec.toNat) := fun i hi ↦ by
    have hi' : i < ps.length := by simpa [seg] using hi
    rw [List.getElem_map]
    refine ProverAsm.Bus.X64.usizeAt_of_bytes fun t ht ↦ ?_
    have e : (seg D.M .v 0 ps.length)[i]'(by rw [hl]; exact hi') = D.M (.v i) := by simp [seg]
    rw [e]
    exact hD.mem (.v i) (show i + 1 ≤ ps.length by omega) t ht
  have hperm : ((seg D.M .v 0 ps.length).map BitVec.toNat).Perm ps := by
    have e : (ps.map (BitVec.ofNat 64)).map BitVec.toNat = ps := by
      rw [List.map_map]; exact (List.map_congr_left (g := id) fun p hp ↦ tn p (pw p hp)).trans (List.map_id ps)
    have := h4.map BitVec.toNat
    rwa [e] at this
  have hsort : ((seg D.M .v 0 ps.length).map BitVec.toNat) = ProverAsm.Model.Sort.stableSort key ps := by
    refine ProverAsm.Model.Sort.eq_stableSort (T := (· < ·)) (fun _ _ h h' ↦ Nat.lt_asymm h h') hinc hperm ?_
    rw [List.pairwise_map]
    refine h5.imp_of_mem fun {x y} hx hy h ↦ ?_
    have kk : ∀ x ∈ seg D.M .v 0 ps.length, (keyOf m.dmem x).toNat = key x.toNat := fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h4.subset hx)
      rw [(hkey p hp).1, tn _ (hkey p hp).2, tn p (pw p hp)]
    unfold Lt' at h
    rw [kk x hx, kk y hy] at h
    exact h
  refine ⟨h1, (hD.regs .rsp).trans h2, ⟨σ, _, ⟨⟨fun r hr ↦ (hD.regs r).trans (h3 r hr), fun p _ hp ↦ hD.kept p hp⟩, rt.inv_frame σ _ _ hinv fun p hp ↦ same p fun h ↦ ?_, LiveApart.kept hla hk, hso, fun p h ↦ .inl h, gotSlots_post hgot hgs hso hga (fun _ h ↦ .inl h) hgot.2.1, rfl, rfl⟩, rfl, fun p hp ho ↦ ?_, hel', hperm, hsort, hD.df⟩, fun p _ hp ↦ ?_⟩
  · rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := InRange.offset h; exact hown i hi hp
    · exact hscr p (ProverAsm.Runtime.LibcWitness.scratch_scratchRet h) hp
  · obtain ⟨i, hi, rfl⟩ := InRange.offset hp; exact hown i hi ho
  · rw [same p fun h ↦ ?_]; · exact hp
    have : (m.dmem.get? p).isSome := by
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h; exact hvm i hi
      · exact mapped_of_scratchRet ⟨s1, s2, s3⟩ (ProverAsm.Runtime.LibcWitness.scratch_scratchRet h)
    rw [Option.isNone_iff_eq_none.mp hp] at this
    cases this

end

#guard_axioms driftsort_closed

end ProverAsm.Bus.X64.Sort.MainB
