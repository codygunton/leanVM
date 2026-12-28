module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.HitsStep

/-!
# `next` (x86-64): the name's count

- `off_meet`: two ranges of one block that meet. `St.vec_tbl`: the names' block and the table's have no common byte.
- `St.elem`: a names' entry is in the names' block, off all that the function owns.
- `s_found` (`12`): the count of the name's pops goes up, and `next` returns its number.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

/-- Two ranges at offsets from one base, both in `N` bytes, that share a byte. -/
theorem off_meet {p q : BitVec 64} {a n b m N : Nat} (h : InRange (p + BitVec.ofNat 64 a) n q) (h' : InRange (p + BitVec.ofNat 64 b) m q)
    (ha : a + n ≤ N) (hb : b + m ≤ N) (hN : N ≤ 2 ^ 64) : a < b + m ∧ b < a + n := by
  unfold InRange at *
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h h'
  have := p.isLt
  have := q.isLt
  omega

section
variable [Kraken.Labels] {c : NC} {cur : List Region} {g : Nat → BitVec 64} {d d' : DataMem} {hn : VecHdr} {vn : List (String × Nat)}
  {ctrl : BitVec 64} {t : RawTable String Nat} {tm : String → Option Nat}

/-- **The names' block and the table's have no common byte.** -/
theorem St.vec_tbl (h : St c cur d hn vn ctrl t tm) {q : BitVec 64} (hq : InWords (hn.block 24) q) :
    ¬ InWords (HashTable.block 24 ctrl t.mask) q := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hq
  have hp := h.held.apart
  have h1 := h.held.own
  rw [h.eq] at hp h1
  have hap := (List.pairwise_append.mp hp).2.2 a ha b hb
  have n1 := (h1 a (List.mem_append_left _ ha)).2.1
  have n2 := (h1 b (List.mem_append_right _ hb)).2.1
  unfold NoWrap at n1 n2
  unfold Apart at hap
  rw [inRange_iff n1] at ha'
  rw [inRange_iff n2] at hb'
  omega

/-- **The names' entries' bytes** are in the names' block. -/
theorem St.elem (h : St c cur d hn vn ctrl t tm) {i o n : Nat} (hi : i < hn.cap.toNat) (ho : o + n ≤ 24) {q : BitVec 64}
    (hq : InRange (hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q) : InWords (hn.block 24) q :=
  elem_in hi (fun b hb ↦ (h.held.own b (by rw [h.eq]; exact List.mem_append_left _ hb)).2.1) hq ho

/-- The table's block's bytes are not the function's. -/
theorem St.tbl_off (h : St c cur d hn vn ctrl t tm) {q : BitVec 64} (hq : InWords (HashTable.block 24 ctrl t.mask) q) : ¬ c.x.Own q := by
  obtain ⟨b, hb, hq⟩ := hq
  exact (h.held.own b (by rw [h.eq]; exact List.mem_append_right _ hb)).2.2 q hq

/-- The names' block's size fits an address. -/
theorem St.capLt (h : St c cur d hn vn ctrl t tm) : 24 * hn.cap.toNat < 2 ^ 64 := by
  by_cases h0 : hn.cap = 0
  · rw [h0]; decide
  · have hm : (hn.ptr, 24 * hn.cap.toNat) ∈ cur := by
      rw [h.eq]
      refine List.mem_append_left _ ?_
      simp only [VecHdr.block, h0, ↓reduceIte]
      exact List.mem_singleton_self _
    have := (h.held.pos _ hm).2.2
    simp only at this
    omega

/-- **A change of bytes of the names' `Vec` alone**, its header and its block, keeps every fact but the `Vec`'s. -/
theorem St.vec_change (h : St c cur d hn vn ctrl t tm) (he : c.Entry)
    (hs : ∀ q, Seen c cur q → ¬ InWords (hn.block 24) q → ¬ InRange c.a.names 24 q → d'.get? q = d.get? q) : (∀ q, c.R q ∨ HeapGot q → d'.get? q = d.get? q) ∧
      (∀ q, InRange c.a.map 32 q ∨ InRange c.a.pr 1 q → d'.get? q = d.get? q) ∧
      RawTableAtBy 24 (strEntryIn c.N) d' c.a.map ctrl t := by
  have hb : ∀ q, InWords (hn.block 24) q → ¬ c.x.Own q := fun q ⟨b, hb, hq⟩ ↦
    (h.held.own b (by rw [h.eq]; exact List.mem_append_left _ hb)).2.2 q hq
  have hW : ∀ q, InRange c.a.names 24 q → c.W q := fun q hq ↦ he.wr (c.a.names, 24) (by simp [nextObjs]) q hq
  have h1 : ∀ q, c.R q ∨ HeapGot q → d'.get? q = d.get? q := fun q hq ↦ hs q (.inl hq) (fun h' ↦ hb q h'
    (hq.elim .inl fun h ↦ .inr (.inr (.inr (.inl h))))) fun h' ↦ by
      rcases hq with hq | ⟨l, hl, -, hin⟩
      · exact (he.fn.sep q (hW q h')).1 hq
      · obtain ⟨i, hi, rfl⟩ := at_off hin
        refine (he.fn.sep _ (hW _ h')).2 l hl i hi ?_
        unfold InRange
        rw [BitVec.sub_self]
        decide
  have h2 : ∀ q, InRange c.a.map 32 q ∨ InRange c.a.pr 1 q → d'.get? q = d.get? q := fun q hq ↦ by
    have hq' : InRegions [(c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)] q := hq.elim (fun h ↦ ⟨(c.a.map, 32), by simp, h⟩)
      fun h ↦ ⟨(c.a.pr, 1), by simp, h⟩
    refine hs q (.inr (.inl hq')) (fun h' ↦ hb q h' (.inr (.inl ?_))) (hq.elim
      (obj_off he (j := 4) rfl (j' := 5) rfl (by decide) (.inl (by decide))) (obj_off he (j := 6) rfl (j' := 5) rfl (by decide) (.inl (by decide))))
    obtain ⟨b, hb', hq'⟩ := hq'
    exact he.wr b (List.mem_cons_of_mem _ hb') q hq'
  refine ⟨h1, h2, tbl_agree h.tbl h.rep (fun b hb ↦ (h.held.own b (by rw [h.eq]; exact List.mem_append_right _ hb)).2.1)
    (fun q hq ↦ h2 q (.inl hq)) (fun q hq ↦ h1 q (.inl (he.names q hq))) (fun q hq ↦ hs q (.inr (.inr (by rw [h.eq]; exact hq.right)))
      (fun h' ↦ h.vec_tbl h' hq) fun h' ↦ h.tbl_off hq (.inr (.inl (hW q h')))) fun h0 q hq ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h.empty h0
  exact h1 q (.inl ((he.empty h4).2 q (h3 ▸ hq)))

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The name's count** (`12`), and the return. -/
theorem s_found (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 12) (fact c cur 12) g st) : Goal rt k c cur 12 g st := by
  replace hA : c.x.At k cur found (fact c cur 12) g st := hA
  obtain ⟨hn, vn, ctrl, t, hf⟩ := hA.at2.p
  have hst := hf.st
  obtain ⟨i, j, x, hh, hone⟩ := hf.hint
  refine hA.walk hp wFound ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  obtain ⟨r1, r2, r3, r4⟩ := ret_found
  obtain ⟨h1, h2, h3⟩ := hA.exit hm hpc (lim := lim0 ++ [(7, 16, 24)]) r1
  have hk := hm.kept_ro hA.at2.wf
  have hv := hf.idx
  have hcap := hst.vec.1.2.2.2
  have hcl := hst.capLt
  generalize hvd : (g 48).toNat = v at *
  have h7 : (found.envAt k g st.data).regions[7]? = some (g 62, 24) := regions_tail (B := found) (more := [(62, 24)]) rfl g (Nat.le_refl 7)
  have b5 := Env.base_eq (base_at (B := found) (more := [(62, 24)]) rfl hf.base.bg k st.data (r := 5) (by decide) rfl)
  have e62 : g 62 = hn.ptr + BitVec.ofNat 64 (24 * v) := by
    have h1 := alias_of hA (x := nameAt (.var 48)) (o := 0) (by decide)
    rw [Env.base_eq h7, name_eval (E := found.envAt k g st.data) (i := .var 48) (I := v) (load_wordAt' (by rw [b5]; exact hst.vec.1.2.1))
      (by show g 48 = _; rw [← hvd, BitVec.ofNat_toNat, BitVec.setWidth_eq])] at h1
    exact (h1.trans (BitVec.add_zero _)).symm
  -- the bytes that the leaf wrote
  have hw : ∀ q, ¬ InRange (hn.ptr + BitVec.ofNat 64 (24 * v + 16)) 8 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hm.sameOutside_within hA.at2.wf (lim := [(7, 16, 24)]) (by rw [writesWithin, r2]; decide) q fun ⟨l, hl, b, sz, hb, h4, h5⟩ ↦ by
      rw [List.mem_singleton] at hl
      subst hl
      cases h7.symm.trans hb
      have hnw := hA.at2.wf.noWrap 7 _ _ h7
      refine hq ?_
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← e62]
      have e : (g 62 + BitVec.ofNat 64 16).toNat = (g 62).toNat + 16 := toNat_add_ofNat _ _ (by omega)
      simp only at h4 h5
      unfold InRange
      rw [BitVec.toNat_sub, e]
      omega
  have hwb : ∀ q, ¬ InWords (hn.block 24) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hw q fun h ↦ hq (hst.elem (by omega) (by decide) h)
  obtain ⟨c1, c2, c3⟩ := hst.vec_change he fun q _ hq _ ↦ hwb q hq
  have hnh : ∀ q, InRange c.a.names 24 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hwb q fun ⟨b, hb, h'⟩ ↦
    (hst.held.own b (by rw [hst.eq]; exact List.mem_append_left _ hb)).2.2 q h' (.inr (.inl (he.wr (c.a.names, 24) (by simp [nextObjs]) q hq)))
  have hheld := hst.held.kept hk
  have hit := iter_next hA (mA := [(62, 24)]) rfl (by decide) hf.base.bg hh (d' := st'.data.dmem) fun q hq ↦ hwb q fun ⟨b, hb, h'⟩ ↦
    (hst.held.own b (by rw [hst.eq]; exact List.mem_append_left _ hb)).2.2 q h' (.inr (.inl (he.wr (c.it, 72) (by simp [nextObjs]) q hq)))
  have hN : ∀ q, c.N q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ c1 q (.inl (he.names q hq))
  -- the entries
  have hent := hst.vec.2.2
  have hsep : ∀ i o n, i < vn.length → o + n ≤ 24 → (i ≠ v ∨ o + n ≤ 16) → ∀ q, InRange (hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun i o n hi ho hd q hq ↦ hw q fun h' ↦ by
    have := off_meet (N := 24 * hn.cap.toNat) hq h' (by omega) (by omega) (by omega)
    omega
  have hvec : VecP c st'.data.dmem hn (vn.modify v fun q ↦ (q.1, q.2 + 1)) := by
    have hwd : ∀ {o x : Nat}, o + 8 ≤ 24 → WordAt st.data.dmem (c.a.names + BitVec.ofNat 64 o) 8 x →
        WordAt st'.data.dmem (c.a.names + BitVec.ofNat 64 o) 8 x := fun ho hw' ↦ word_agree hw' fun q hq ↦
      hnh q (inRange_sub hq ho (by decide))
    refine ⟨⟨?_, hwd (o := 8) (by decide) hst.vec.1.2.1, by rw [List.length_modify]; exact hwd (o := 16) (by decide) hst.vec.1.2.2.1,
      by rw [List.length_modify]; exact hcap⟩, by rw [List.length_modify]; exact hst.vec.2.1, fun i hi ↦ ?_⟩
    · have := hwd (o := 0) (by decide) (by rw [BitVec.add_zero]; exact hst.vec.1.1)
      rwa [BitVec.add_zero] at this
    · rw [List.length_modify] at hi
      obtain ⟨n1, n2⟩ := hent i hi
      have hname : ((vn.modify v fun q ↦ (q.1, q.2 + 1))[i]'(by rw [List.length_modify]; exact hi)).1 = vn[i].1 := by
        rw [List.getElem_modify]; split <;> rfl
      refine ⟨by rw [hname]; exact nameIn_agree n1 (fun q hq ↦ hsep i 0 16 hi (by decide) (.inr (by decide)) q hq) hN, ?_⟩
      by_cases hiv : v = i
      · subst hiv
        have h16 := word_write hm h7 (o := 16) (n := 8) (by decide) (v := .bin .add .W64 (.load 7 16 8) (.lit 1)) (fun l hl ↦ by
          rw [r2]
          have : ∀ l < 8, findWrite 7 (16 + l) [⟨7, 16, 8, .bin .add .W64 (.load 7 16 8) (.lit 1)⟩] =
            some (.bin .add .W64 (.load 7 16 8) (.lit 1), l) := by decide
          exact this l hl) (x := vn[v].2 + 1) (by
          have hl : (found.envAt k g st.data).load 7 16 8 = BitVec.ofNat 64 vn[v].2 := load_word (by rw [Env.base_eq h7, e62]; exact n2)
          show (BinOp.apply .add .W64 ((found.envAt k g st.data).load 7 16 8) (BitVec.ofNat 64 1)).toNat = _
          rw [hl]
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [← BitVec.ofNat_add]
          exact toNat_of_ofNat rfl (hf.pops _ (List.getElem_mem hi))) (hf.pops _ (List.getElem_mem hi))
        rw [List.getElem_modify_eq]
        rw [e62] at h16
        exact h16
      · have e : ((vn.modify v fun q ↦ (q.1, q.2 + 1))[i]'(by rw [List.length_modify]; exact hi)) = vn[i] := by
          rw [List.getElem_modify]; exact ite_eq_right hiv
        rw [e]
        refine word_agree n2 fun q hq ↦ hsep i 16 8 hi (by decide) (.inl (Ne.symm hiv)) q ?_
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact hq
  refine ⟨h1, h2, h3, ret_some hh (h' := ⟨hn, ctrl, t⟩) (hm.df.trans hf.base.df) (.of_eq hst.eq) hheld hst.empty hit hone
    (hm.regs .rax (.lit 1) r3) ?_ ⟨hvec.1, hvec.2.1, hvec.2.2, c3, ?_, word_agree hst.flag fun q hq ↦ c2 q (.inr hq), hst.noDel⟩⟩
  · rw [show reg st'.data .rdx = g 48 from hm.regs .rdx (.var 48) r4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hvd]
  · rw [nameMap_modify _ _ (fun q ↦ (q.1, q.2 + 1)) fun _ ↦ rfl]
    exact hst.rep

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
