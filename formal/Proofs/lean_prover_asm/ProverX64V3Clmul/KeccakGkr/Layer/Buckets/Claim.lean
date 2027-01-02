module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.ClaimBody
import ProverAsm.Heavy

/-!
# `pack_products_buckets`' claim closure: its claims' walk (x86-64)

- `holds_sums`, `sums_holds`: a slot's sums, as `SlotHolds` and as the body have them. `tasks_congr`: the tasks' effect is by the `1536` sums.
- `new_slot` (`39 → 75`): an empty slot gets its blocks. `partRuns`: **`PartRuns`**.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.FieldE (F192 F192Unreduced)

public section

/-! ## The sums -/

theorem lane_num (x : BitVec 128) {i : Nat} (hi : i < 2) : BitVec.ofNat 64 ((x >>> (64 * i)).toNat % 2 ^ 64) = x.lane 64 i := by
  apply BitVec.eq_of_toNat_eq
  rcases i with _ | _ | i
  · simp [BitVec.lane]
  · simp [BitVec.lane]
  · omega

theorem unred_q (u : F192Unreduced) {k : Nat} (hk : k < 6) : BitVec.ofNat 64 ((([u.d0, u.d1, u.d2].getD (k / 2) 0) >>> (64 * (k % 2))).toNat % 2 ^ 64) = Prove.qOf u k := by
  rw [lane_num _ (Nat.mod_lt _ (by decide))]
  rcases k with _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega

theorem tasks_congr {M : PartModel} : ∀ (l : List Nat) {s s' : ℕ → F192Unreduced}, (∀ n < 1536, s n = s' n) → ∀ n < 1536, l.foldl (partTask M) s n = l.foldl (partTask M) s' n
  | [], _, _, h => h
  | t :: l, s, s', h => tasks_congr l fun n hn ↦ by
    unfold partTask
    rw [sumsLoop_eq, sumsLoop_eq]
    unfold addTask
    rw [h n hn]

theorem qOf_inj {u v : F192Unreduced} (h : ∀ j < 6, Prove.qOf u j = Prove.qOf v j) : u = v := by
  rw [← Prove.ofQ_qOf u, ← Prove.ofQ_qOf v]
  simp only [Prove.ofQ, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)]

/-- The sums of the slot, as the body has them. -/
theorem holds_sums {E : PartEnv} {i : Nat} {v : ℕ → F192Unreduced} {d : DataMem} {L : Lay} (hL : L.sums = (slotPlace d E i).sums)
    (h : ∀ n < 1536, UnredAt d ((slotPlace d E i).sums + BitVec.ofNat 64 (48 * n)) (v n)) : SumsAt L v d := fun n hn j hj ↦ by
  show wordAt d (L.sums + _) = _
  rw [hL, BitVec.ofNat_add, ← BitVec.add_assoc]
  unfold wordAt
  rw [(h n hn j hj).2]
  exact unred_q _ hj

theorem sums_holds {E : PartEnv} {i : Nat} {v : ℕ → F192Unreduced} {d : DataMem} {L : Lay} (hL : L.sums = (slotPlace d E i).sums) (hm : Mapped d L.sums sumsBytes)
    (h : SumsAt L v d) : ∀ n < 1536, UnredAt d ((slotPlace d E i).sums + BitVec.ofNat 64 (48 * n)) (v n) := fun n hn j hj ↦ by
  have h1 : wordAt d (L.sums + BitVec.ofNat 64 (48 * n + 8 * j)) = Prove.qOf (v n) j := h n hn j hj
  rw [hL, BitVec.ofNat_add, ← BitVec.add_assoc, ← unred_q _ hj] at h1
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rw [← hL, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact hm _ (show _ < 73728 by omega)
  · have := congrArg BitVec.toNat h1
    unfold wordAt at this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)] at this
    exact this

/-- Zero bytes are zero sums. -/
theorem zero_sums {L : Lay} {d : DataMem} (h : ∀ i < sumsBytes, d.get? (L.sums + BitVec.ofNat 64 i) = some 0) : SumsAt L zeroSums d := fun n hn j hj ↦ by
  have hz : wordAt d (L.sums + BitVec.ofNat 64 (48 * n + 8 * j)) = 0#64 := by
    have h0 : wordOf d (L.sums + BitVec.ofNat 64 (48 * n + 8 * j)) 8 = 0 := by
      unfold wordOf
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi := List.mem_range.1 hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (show _ < 73728 by omega)]
      simp
    unfold wordAt
    rw [h0]
  refine Eq.trans hz ?_
  rcases j with _ | _ | _ | _ | _ | _ | j <;> first | omega | rfl | (unfold zeroSums Prove.qOf; decide)

/-! ## A new slot -/

section
variable [Host] {rt : Runtime} {S S' k : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {sl : BitVec 64} {tb : BitVec 64}
  {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **An empty slot gets its blocks** (`39 → 75`): three `calloc`s, each of which may be the claim's stop. -/
theorem Cl.new_slot (c : Cl rt S S' R W m0) (hp : Placed code k) (hst : ∀ s, ClaimNull (partCalls k) s → stop s) {st : MachineState} (h : Bd S k R W m0 39 st) (hbx : reg st.data .rbx = sl)
    (hm : Mapped m0.dmem sl 72) (hnw : NoWrap sl 72) (hW : ∀ q, InRange sl 72 q → W q) (hRW : ∀ q, R q ∨ HeapGot q → ¬ InRange sl 72 q) (hlt : (reg m0 .rsi).toNat < (reg m0 .rdx).toNat)
    (hMid : ∀ bs d, (∀ q, W q → d.get? q = m0.dmem.get? q) → Mid bs d)
    (next : ∀ p1 p2 p3 st1, Bd S k R (fun _ ↦ False) m0 75 st1 → reg st1.data .rbx = sl → reg st1.data .r13 = reg st.data .r13 →
      Slt S R W m0 [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)] sl p1 p2 p3 st1.data.dmem → (∀ i < sumsBytes, st1.data.dmem.get? (p3 + BitVec.ofNat 64 i) = some 0) →
      Eventually (Conf.claim rt (AllocRd S R W m0 [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)]) (AllocWr S W m0 [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)])).tr
        (fun st2 ↦ stop st2 ∨ Ran S W m0 [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)] st1.data.dmem st2.data.dmem ∧ End [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)] st2) st1) :
    AllocGo rt S tb R W m0 Mid stop End 3 [] st := by
  obtain ⟨cS, d1, d2, d3, e15, f0, f1, f2, f3, f4, f5⟩ := ca_regs
  obtain ⟨gf, gf3⟩ := cf_regs
  have W' : ∀ {d : DataMem}, Pm S R W m0 d → ∀ q, W q → d.get? q = m0.dmem.get? q := fun pm q hq ↦ pm.fix q (.inr (.inl hq))
  have ranS : ∀ {bs : List (BitVec 64 × Nat)} {d d' : DataMem}, (∀ q, d'.get? q = d.get? q) → Kept d d' → Ran S W m0 bs d d' := fun h1 h2 ↦ ⟨fun q _ ↦ h1 q, h2⟩
  refine c.call (N := 2) hp uC1 (cS _ (by simp)) d1 (by decide) (by decide) h ⟨fun _ h ↦ (nomatch h), .nil⟩ fun sa s1 b1 _ _ h1 bx1 r131 r151 _ hb1 hr1 ↦ ⟨hMid _ _ (W' h1.pm), ?_⟩
  refine AllocGo.run (c.test (stop := stop) hp hst (fun _ h ↦ .inl h) uN1 (cn_regs _ (by simp)) uF1 (gf _ (by simp)) (by decide) (by simp [partCalls]) h1 (fun h ↦ (hr1.resolve_right fun h' ↦ h'.1 h).2.2) fun t1 ne1 h1' k1 m1 kp1 ↦ .done _ (.inr ⟨ranS m1 kp1, ?_⟩))
  obtain ⟨-, rfl, al1, -⟩ := hr1.resolve_left fun h ↦ ne1 h.1
  have hsB : ∀ {bs : List (BitVec 64 × Nat)} {d d' : DataMem}, Hs S R W m0 bs d → Kept d d' → Hs S R W m0 bs d' := fun h hk ↦
    ⟨fun b hb ↦ ⟨(h.each b hb).1, fun i hi ↦ hk _ ((h.each b hb).2.1 i hi), (h.each b hb).2.2⟩, h.pw⟩
  refine c.call (N := 1) hp uC2 (cS _ (by simp)) d2 (by decide) (by decide) h1' (hsB hb1 kp1) fun sa2 s2 b2 hm2 _ h2 bx2 r132 r152 _ hb2 hr2 ↦ ⟨hMid _ _ (W' h2.pm), ?_⟩
  refine AllocGo.run (c.test (stop := stop) hp hst (fun _ h ↦ .inl h) uN2 (cn_regs _ (by simp)) uF2 (gf _ (by simp)) (by decide) (by simp [partCalls]) h2 (fun h ↦ (hr2.resolve_right fun h' ↦ h'.1 h).2.2) fun t2 ne2 h2' k2 m2 kp2 ↦ .done _ (.inr ⟨ranS m2 kp2, ?_⟩))
  obtain ⟨-, rfl, -, -⟩ := hr2.resolve_left fun h ↦ ne2 h.1
  refine c.call (N := 0) hp uC3 (cS _ (by simp)) d3 (by decide) (by decide) h2' (hsB hb2 kp2) fun sa3 s3 b3 hm3 hwf3 h3 bx3 r133 r153 fr3 hb3 hr3 ↦ ⟨hMid _ _ (W' h3.pm), ?_⟩
  refine AllocGo.run (c.test (stop := stop) hp hst (fun _ h ↦ .inl h) uN3 (cn_regs _ (by simp)) uF3 gf3 (by decide) (by simp [partCalls]) h3 (fun h ↦ (hr3.resolve_right fun h' ↦ h'.1 h).2.2) fun t3 ne3 h3' k3 m3 kp3 ↦ ?_)
  obtain ⟨-, rfl, -, z3⟩ := hr3.resolve_left fun h ↦ ne3 h.1
  have hb3 := hsB hb3 kp3
  generalize hp1 : reg s1.data .rax = p1 at *
  generalize hp2 : reg s2.data .rax = p2 at *
  generalize hp3 : reg s3.data .rax = p3 at *
  have bxt : reg t3.data .rbx = sl := (((((k3 _).trans bx3).trans ((k2 _).trans bx2)).trans (k1 _)).trans bx1).trans hbx
  have r13t : reg t3.data .r13 = reg st.data .r13 := ((((k3 _).trans r133).trans ((k2 _).trans r132)).trans (k1 _)).trans r131
  have r15t : reg t2.data .r15 = p1 := ((k2 _).trans r152).trans ((hm2.regs _ _ e15).trans ((k1 .rax).trans hp1))
  have fw : ∀ j < 6, wordAt t3.data.dmem (frm m0 + BitVec.ofNat 64 (7648 + 8 * j)) = slW p1 p2 p3 j := fun j hj ↦ by
    rw [wordAt_congr' fun _ _ ↦ m3 _, fr3 _ (by omega)]
    have := gE_w hwf3 hm3 (r := 0) (o := 7656 + 8 * j) (n := 10760) (a := frm m0 - 8#64) rfl (by omega)
    rw [show frm m0 + BitVec.ofNat 64 (7648 + 8 * j) = frm m0 - 8#64 + BitVec.ofNat 64 (7656 + 8 * j) by
      rw [show 7656 + 8 * j = 8 + (7648 + 8 * j) by omega, BitVec.ofNat_add 8, ← BitVec.add_assoc, show frm m0 - 8#64 + BitVec.ofNat 64 8 = frm m0 from BitVec.sub_add_cancel _ _], this]
    rcases j with _ | _ | _ | _ | _ | _ | j
    · rw [f0]; rfl
    · rw [f1]; exact r15t
    · rw [f2]; rfl
    · rw [f3]; rfl
    · rw [f4]; exact (k2 .rax).trans hp2
    · rw [f5]; rfl
    · omega
  refine .done _ (.inr ⟨ranS m3 kp3, ?_⟩)
  refine AllocGo.run (c.store (bs := [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)]) hp h3' bxt ((k3 _).trans hp3) hm hnw (fun i hi ↦ hW _ (inRange_ofNat hi (by decide))) hRW fw hlt fun s4 h4 bx4 r134 w4 o4 kp4 ↦ ?_)
  have noL : ∀ {q}, ¬ scratchRet m0 S q → ¬ InRange sl 72 q → s4.data.dmem.get? q = t3.data.dmem.get? q := fun h5 h6 ↦ o4 _ fun h ↦ h.elim (fun h ↦ h5 (c.lo_stk h)) h6
  refine .done _ (.inr ⟨⟨fun q hq ↦ o4 q fun h ↦ hq (h.elim (fun h ↦ .inr (.inl (c.lo_stk h))) fun h ↦ .inl (hW q h)), kp4⟩, ?_⟩)
  rw [AllocGo]
  have E3 : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], b ∈ [(p3, sumsBytes), (p2, rowsBytes), (p1, plBytes)] := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    exact hb.elim (fun h ↦ .inr (.inr h)) fun h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl
  have hpw := hb3.pw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hpw
  have bk : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q ∧ ¬ (R q ∨ HeapGot q) ∧ ¬ InRange sl 72 q := fun b hb q hq ↦ by
    have := (hb3.each b (E3 b hb)).2.2.2 q hq
    exact ⟨fun h ↦ this (.inr (.inr (.inl h))), fun h ↦ this (h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))), fun h ↦ this (.inr (.inl (hW q h)))⟩
  refine next p1 p2 p3 s4 h4 bx4 (r134.trans r13t) ⟨w4, fun i hi ↦ kp4 _ ?_, hnw, fun q hq ↦ ⟨.inr (.inl (hW q hq)), c.off q (.inr (.inl (hW q hq)))⟩, fun b hb ↦ ?_, ?_, al1⟩ fun i hi ↦ ?_
  · rw [W' h3'.pm _ (hW _ (inRange_ofNat hi (by decide)))]
    exact hm i hi
  · obtain ⟨e1, e2, e3, -⟩ := hb3.each b (E3 b hb)
    exact ⟨fun i hi ↦ kp4 _ (e2 i hi), e3, fun q hq ↦ ⟨.inr (.inr (.inr (.inr ⟨b, E3 b hb, hq⟩))), .inr (.inr ⟨b, E3 b hb, hq⟩), bk b hb q hq⟩⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil]
    exact ⟨⟨fun q h5 h6 ↦ hpw.2 q h6 h5, fun q h5 h6 ↦ hpw.1.2 q h6 h5⟩, fun q h5 h6 ↦ hpw.1.1 q h6 h5⟩
  · have hq := bk (p3, sumsBytes) (by simp) _ (inRange_ofNat (a := p3) hi (show 73728 ≤ 2 ^ 64 by decide))
    rw [noL hq.1 hq.2.2, m3]
    exact z3 i hi

end

end

/-! ## The claim -/

public section

theorem val_snoc {E : PartEnv} {M : PartModel} (ks : List Claim) (c : Claim) : (partSlot E M).val (ks ++ [c]) = (List.range' c.start (c.stop - c.start)).foldl (partTask M) ((partSlot E M).val ks) :=
  WSlot.val_append ks c

section
variable [Host] {rt : Runtime} {S S' k : Nat} {E : PartEnv} {M : PartModel} {e : DataMem}

/-- The claim at its entry. -/
theorem claim_cl (h : PartIn rt S S' E M e) {job : Job} {cell : BitVec 64} {tb : BitVec 64} {c : Claim} {m : MachineData} (hw : c.worker < M.T)
    (hp : ClaimPre S job cell (fun _ ↦ True) (PartJ E M) (fun _ _ ↦ True) c m) (hg : GotSeen m S) (hn : NumSeen S (PartJ E M) tb c.worker m)
    (hh : HeldOk S (RdNum True tb (PartRd E M)) ((partSlot E M).Wr (fun _ _ ↦ False) c) m ((partSlot E M).slots.H c.worker m.dmem)) :
    Cl rt S S' (RdNum True tb (PartRd E M)) ((partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c) m ∧
      ∀ q, RdNum True tb (PartRd E M) q ∨ HeapGot q → ¬ ((partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c) q := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hp
  have hline : ∀ q, (partSlot E M).Line c.worker q → InRange E.slots (128 * M.T) q := fun q hq ↦ h.line_slots hw hq
  have gotS : ∀ q, HeapGot q → ¬ scratchRet m S q := fun q ⟨l, hl, _, hi⟩ hs ↦ by
    obtain ⟨h1, h2⟩ := (Sym.inRange_iff (hg.1 l hl).2).1 hi
    obtain ⟨i, hi', rfl⟩ := addr_of_range h1 h2
    refine (hg.2 _ hs) l hl i hi' ?_
    have := inRange_ofNat (a := gotAddr l + BitVec.ofNat 64 i) (i := 0) (n := 1) (by decide) (by decide)
    rwa [show gotAddr l + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = gotAddr l + BitVec.ofNat 64 i from BitVec.add_zero _] at this
  have held : ∀ {q}, InWords ((partSlot E M).slots.H c.worker m.dmem) q → ¬ AllocRd S (RdNum True tb (PartRd E M)) ((partSlot E M).Wr (fun _ _ ↦ False) c) m [] q := fun ⟨b, hb, hq⟩ ↦ (hh.each b hb).2.2.2.2.2 _ hq
  refine ⟨⟨p4, h.room, h.budget, ⟨p5, p10⟩, fun q hq hs ↦ ?_, hg.1⟩, fun q hq hW ↦ ?_⟩
  · rcases hq with (hq | ⟨-, hq⟩) | (hq | hq) | hq
    · exact p6 q hs (.inl hq)
    · exact hn.stack q hq hs
    · exact p6 q hs (.inr (hline q (hq.resolve_right id)))
    · exact held hq (.inr (.inr (.inl hs)))
    · exact gotS q hq hs
  · rcases hW with hW | hW
    · have hs := hline q (hW.resolve_right id)
      rcases hq with (hq | ⟨-, hq⟩) | hq
      · exact h.slotsApart q hs hq
      · exact hn.job q hq (.inr hs)
      · exact h.slotsGot q hs hq
    · exact held hW (hq.elim .inl fun h ↦ .inr (.inr (.inr (.inl h))))

omit [Host] in
/-- A full slot's words. -/
theorem holds_words {i : Nat} {v : ℕ → F192Unreduced} {d : DataMem} (h : SlotHolds E i v d) : ∀ j < 9, wordAt d (slotAddr E i + BitVec.ofNat 64 (8 * j)) =
    slW (slotPlace d E i).pl (slotPlace d E i).rows (slotPlace d E i).sums j := fun j hj ↦ by
  have hw : ∀ j' < 9, j' % 3 ≠ 1 → wordAt d (slotAddr E i + BitVec.ofNat 64 (8 * j')) = BitVec.ofNat 64 (if j' < 6 then 1 else 1536) := fun j' h1 h2 ↦ by
    unfold wordAt
    rw [(h.1 j' h1 h2).2]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact hw 0 (by decide) (by decide)
  · rfl
  · exact hw 2 (by decide) (by decide)
  · exact hw 3 (by decide) (by decide)
  · rfl
  · exact hw 5 (by decide) (by decide)
  · exact hw 6 (by decide) (by decide)
  · rfl
  · exact hw 8 (by decide) (by decide)
  · omega

omit [Host] in
/-- The words of a slot make it a full one. -/
theorem words_holds {i : Nat} {v : ℕ → F192Unreduced} {d : DataMem} {p1 p2 p3 : BitVec 64} {m0 : MachineData} (hw : ∀ j < 9, wordAt d (slotAddr E i + BitVec.ofNat 64 (8 * j)) = slW p1 p2 p3 j)
    (hm : Mapped d (slotAddr E i) 72) (h3 : Mapped d p3 sumsBytes) (al : p1.toNat % 16 = 0) (h : SumsAt (layOf m0 p1 p2 p3) v d) :
    slotPlace d E i = ⟨p1, p2, p3⟩ ∧ wordOf d (slotAddr E i) 8 ≠ emptyWord ∧ SlotHolds E i v d := by
  have hp : slotPlace d E i = ⟨p1, p2, p3⟩ := by
    unfold slotPlace
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl, show (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * 7) from rfl,
      hw 1 (by decide), hw 4 (by decide), hw 7 (by decide)]
    rfl
  have num : ∀ j < 9, wordOf d (slotAddr E i + BitVec.ofNat 64 (8 * j)) 8 = (slW p1 p2 p3 j).toNat := fun j hj ↦ by
    rw [← hw j hj]; unfold wordAt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)]
  refine ⟨hp, fun h0 ↦ ?_, fun j hj hj' ↦ ⟨fun u hu ↦ ?_, (num j hj).trans ?_⟩, sums_holds (L := layOf m0 p1 p2 p3) (by rw [hp]) h3 h, by rw [hp]; exact al⟩
  · have := num 0 (by decide)
    rw [show slotAddr E i + BitVec.ofNat 64 (8 * 0) = slotAddr E i from BitVec.add_zero _, h0] at this
    exact absurd (show emptyWord = 1 from this) (by decide)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | omega | rfl

/-- **The return**: the worker's slot is full, and one claim further. -/
theorem claim_end {job : Job} {c : Claim} {m : MachineData} {bs : List (BitVec 64 × Nat)} {p1 p2 p3 : BitVec 64} {s : MachineState} (pc : s.pc = retOf m) (rsp : rspOf s.data = rspOf m + 8#64)
    (rg : ∀ g, calleeSaved g = true → reg s.data g = reg m g) (df : s.data.df = false) (hw : ∀ j < 9, wordAt s.data.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * j)) = slW p1 p2 p3 j)
    (hm : Mapped s.data.dmem (slotAddr E c.worker) 72) (h3 : Mapped s.data.dmem p3 sumsBytes) (al : p1.toNat % 16 = 0)
    (hv : ∀ ks, (partSlot E M).After c.worker ks m.dmem → SumsAt (layOf m p1 p2 p3) ((partSlot E M).val (ks ++ [c])) s.data.dmem)
    (hb : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], b ∈ (partSlot E M).slots.H c.worker m.dmem ∨ b ∈ bs)
    (hb' : ∀ b ∈ (partSlot E M).slots.H c.worker m.dmem, b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)]) (hs : ∃ v, SumsAt (layOf m p1 p2 p3) v s.data.dmem) :
    SlotEnd (partSlot E M).slots (fun _ _ _ ↦ True) c m bs s := by
  have _ := job
  obtain ⟨v, hv0⟩ := hs
  obtain ⟨e1, e2, -⟩ := words_holds hw hm h3 al hv0
  have hH : (partSlot E M).slots.H c.worker s.data.dmem = [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)] := by
    show (if wordOf s.data.dmem (slotAddr E c.worker) 8 = emptyWord then [] else (slotPlace s.data.dmem E c.worker).blocks) = _
    rw [ite_eq_right e2, e1]
    rfl
  refine ⟨pc, rsp, rg, df, ⟨trivial, fun b h ↦ hb b (by rwa [hH] at h), fun ks hk ↦ ?_⟩, fun b h ↦ by rw [hH]; exact hb' b h⟩
  show (if ks ++ [c] = [] then _ else _)
  rw [ite_eq_right (by simp)]
  exact ⟨e2, (words_holds hw hm h3 al (hv ks hk)).2.2⟩

end

end

public section

/-- **`PartRuns`**: each claim of `pack_products_buckets`' job does its tasks on its worker's sums, or stops at a `calloc` that failed. -/
theorem partRuns : PartRuns := by
  intro _ k kL S S' rt tbs cell vt stop e hp hpL hst E M h c hc m ks hpre hg hn hJ hu he hI hh
  have hn := hn trivial
  have hwT := hc.2.2
  obtain ⟨cl, hRW⟩ := claim_cl h hwT hpre hg hn hh
  obtain ⟨p1, p2, p3, -, -, -, -, -, -, -⟩ := hpre
  generalize htb : tbs c.worker = tb at *
  have hlineS : ∀ q, (partSlot E M).Line c.worker q → InRange E.slots (128 * M.T) q := fun q hq ↦ h.line_slots hwT hq
  have eqR : ∀ q, PartRd E M q → m.dmem.get? q = e.get? q := fun q hq ↦ he q ⟨.inl hq, fun hl ↦ h.slotsApart q (hlineS q hl) hq⟩
  have sub72 : ∀ q, InRange (slotAddr E c.worker) 72 q → (partSlot E M).Line c.worker q := fun q hq ↦ Nat.lt_of_lt_of_le hq (show 72 ≤ 128 by decide)
  have hW : ∀ q, InRange (slotAddr E c.worker) 72 q → (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c q := fun q hq ↦ .inl (.inl (sub72 q hq))
  have hT64 : M.T ≤ 2 ^ 57 := by have := h.slotsNw; omega
  have hslm : Mapped m.dmem (slotAddr E c.worker) 72 := fun i hi ↦ hJ _ (.inr (hlineS _ (sub72 _ (inRange_ofNat hi (by decide)))))
  have hslw : NoWrap (slotAddr E c.worker) 72 := by
    have h1 := h.slotsNw
    show (slotAddr E c.worker).toNat + 72 ≤ 2 ^ 64
    rw [slotAddr, Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have rsi : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← p2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have rdx : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← p3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt : (reg m .rsi).toNat < (reg m .rdx).toNat := by rw [p2, p3]; exact hc.1
  have hMid : ∀ bs d, (∀ q, (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c q → d.get? q = m.dmem.get? q) →
      SlotMid (partSlot E M).slots c.worker ((partSlot E M).slots.H c.worker m.dmem) bs d := fun bs d hd ↦ by
    have : (partSlot E M).slots.H c.worker d = (partSlot E M).slots.H c.worker m.dmem := h.ok.use.blocks _ _ _ fun q hq ↦ hd q (hq.imp_left .inl)
    exact ⟨fun b hb ↦ by rw [this]; exact hb, fun b hb ↦ .inl (by rwa [this] at hb)⟩
  -- the job's ranges at the claim's entry
  have jin : ∀ d : DataMem, (∀ q, PartRd E M q → d.get? q = m.dmem.get? q) → Jin rt S S' E M (RdNum True tb (PartRd E M)) e d := fun d hd ↦ ⟨h, fun _ hq ↦ .inl hq, fun q hq ↦ (hd q hq).trans (eqR q hq)⟩
  have j0 := jin m.dmem fun _ _ ↦ rfl
  obtain ⟨nEnv, nView, nRun, -, -, -, -, -, -, -, -, nTls, -⟩ := h.noWrap
  have own : ∀ {x : BitVec 64} {n : Nat}, 0 < n → n ≤ 2 ^ 64 → NoWrap x n → (∀ q, InRange x n q → PartRd E M q) →
      Own (RdNum True tb (PartRd E M)) ((partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c) m.dmem (x, n) := fun h1 h2 h3 h4 ↦
    ⟨h1, fun i hi ↦ by rw [eqR _ (h4 _ (inRange_ofNat hi h2))]; exact h.mapped _ (h4 _ (inRange_ofNat hi h2)), h3, fun i hi ↦ .inl (.inl (h4 _ (inRange_ofNat hi h2)))⟩
  have self : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have z0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x ↦ (BitVec.add_zero x).symm
  have q1 : ∀ q, InRange E.env 16 q → PartRd E M q := fun q h ↦ .inl h
  have q2 : ∀ q, InRange E.view 24 q → PartRd E M q := fun q h ↦ .inr (.inl h)
  have q3 : ∀ q, InRange (E.run + 16#64) 8 q → PartRd E M q := fun q h ↦ .inr (.inr (.inl h))
  have q12 : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → PartRd E M q := fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
  have oE := own (x := E.env) (n := 16) (by decide) (by decide) nEnv q1
  have w1 := (j0.word (y := E.env) (n := 16) (o := 0) (z0 _) (by decide) (by decide) q1 h.env.1).trans (self _)
  have w2 := (j0.word (y := E.env) (n := 16) (o := 8) rfl (by decide) (by decide) q1 h.env.2).trans (self _)
  have w3 := (j0.word (y := E.view) (n := 24) (o := 0) (z0 _) (by decide) (by decide) q2 h.view.1).trans (self _)
  have w4 := j0.word (y := E.view) (n := 24) (o := 8) rfl (by decide) (by decide) q2 h.view.2.1
  have w5 := j0.word (y := E.view) (n := 24) (o := 16) rfl (by decide) (by decide) q2 h.view.2.2
  have w6 := (j0.word (y := E.run + 16#64) (n := 8) (o := 0) (z0 _) (by decide) (by decide) q3 h.run).trans (self _)
  show AllocGo rt S tb _ _ m _ stop _ (3 + 1) [] ⟨m, Host.addrOf (k + 0)⟩
  rw [AllocGo]
  refine cl.enter hp p1 oE fun st1 pc1 ca1 ran1 di1 bx1 r151 ↦ .done _ (.inr ⟨ran1, .tls (cl.heapCall ca1) pc1 (fun q hq ↦ .inl (q12 q (by rwa [di1] at hq))) (by rw [di1]; exact nTls) fun st2 hc2 hrax ↦ ?_⟩)
  have b2 := (cl.back ca1 hc2).1
  have Wm : ∀ {d : DataMem}, Pm S (RdNum True tb (PartRd E M)) ((partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c) m d →
    ∀ q, (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c q → d.get? q = m.dmem.get? q := fun pm q hq ↦ pm.fix q (.inr (.inl hq))
  have Rm : ∀ {W' : BitVec 64 → Prop} {d : DataMem}, Pm S (RdNum True tb (PartRd E M)) W' m d → ∀ q, PartRd E M q → d.get? q = m.dmem.get? q := fun pm q hq ↦ pm.fix q (.inl (.inl hq))
  have ax : reg st2.data .rax = tb := by
    rw [hrax, di1, (jin _ (Rm ca1.pm)).num h.tls.2 fun i hi ↦ ?_, BitVec.add_zero]
    rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 (8 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact q12 _ (inRange_ofNat (by omega) (by decide))
  refine ⟨hMid _ _ (Wm b2.pm), AllocGo.run (cl.slot hp b2 ax ((hc2.regs .rbx rfl).trans (bx1.trans w1)) ((hc2.regs .r15 rfl).trans r151) (w := c.worker) (T := M.T) (rn := E.run) (sl := slotAddr E c.worker)
    (own (by decide) (by decide) nView q2) ⟨show 0 < 8 by decide, hn.word.1, hn.noWrap, fun i hi ↦ .inl (.inr ⟨trivial, inRange_ofNat hi (by decide)⟩)⟩ oE (own (by decide) (by decide) nRun q3)
    ⟨show 0 < 72 by decide, hslm, hslw, fun i hi ↦ .inr (.inl (hW _ (inRange_ofNat hi (by decide))))⟩ w4 w5 (by unfold wordAt; rw [hn.word.2]) w2 hwT (by omega) (by rw [w3]; rfl) hlt
    fun st3 bx3 r133 so3 kp3 hcase ↦ .done _ (.inr ⟨cl.ran so3 kp3, ?_⟩))⟩
  have hsw : wordAt m.dmem (slotAddr E c.worker) = 18446744073709551615#64 ↔ wordOf m.dmem (slotAddr E c.worker) 8 = emptyWord := by
    unfold wordAt
    have := wordOf_lt_pow m.dmem (slotAddr E c.worker) 8
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by assumption)] at this; exact this
    · intro h; rw [h]; rfl
  have hab : c.start < c.stop ∧ c.stop ≤ M.tasks := ⟨hc.1, hc.2.1⟩
  rcases hcase with ⟨b3, he0⟩ | ⟨b3, he0⟩
  · have he0 := hsw.1 he0
    have hH : (partSlot E M).slots.H c.worker m.dmem = [] := ite_eq_left he0
    refine cl.new_slot hp hst b3 bx3 hslm hslw hW (fun q hq hl ↦ hRW q hq (hW q hl)) hlt hMid fun p1 p2 p3 s4 h4 bx4 r134 slt z ↦ ?_
    refine cl.body hp hpL h.call h4 slt (jin _ (Rm h4.pm)) hab rsi rdx bx4 (r134.trans (r133.trans w6)) (acc := zeroSums) (zero_sums z) fun s5 pc5 rsp5 rg5 df5 sm5 same5 kp5 ↦ .done _ (.inr ⟨⟨fun q hq ↦ same5 q (fun hs ↦ hq (.inr (.inl hs))) fun b hb hi ↦ hq (((slt.blk b hb).2.2 q hi).2.1), kp5⟩, ?_⟩)
    have hls : ∀ q, InRange (slotAddr E c.worker) 72 q → s5.data.dmem.get? q = s4.data.dmem.get? q := fun q hq ↦ same5 q (slt.rd q hq).2 fun b hb hi ↦ ((slt.blk b hb).2.2 q hi).2.2.2.2 hq
    refine claim_end (job := partJob E M vt (Host.addrOf (k + 0))) pc5 rsp5 rg5 df5 (fun j hj ↦ (wordAt_congr' fun i hi ↦ hls _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_ofNat (by omega) (by decide))).trans (slt.wd j hj))
      (fun i hi ↦ kp5 _ (slt.map i hi)) (fun i hi ↦ kp5 _ ((slt.blk (p3, sumsBytes) (by simp)).1 i hi)) slt.al (fun ks' hk ↦ ?_) (fun b hb ↦ .inr ?_) (fun b hb ↦ by rw [hH] at hb; cases hb) ⟨_, sm5⟩
    · have : ks' = [] := by
        by_contra hne
        have hk : (if ks' = [] then _ else _) := hk
        rw [ite_eq_right hne] at hk
        exact hk.1 he0
      subst this
      rw [val_snoc]
      exact sm5
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.elim (fun h ↦ .inr (.inr h)) fun h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl
  · have he0 := fun h ↦ he0 (hsw.2 h)
    -- the slot holds the sums of the worker's claims so far
    have full : ∀ ks', (partSlot E M).After c.worker ks' m.dmem → SlotHolds E c.worker ((partSlot E M).val ks') m.dmem := fun ks' hk ↦ by
      have hk : (if ks' = [] then wordOf m.dmem (slotAddr E c.worker) 8 = emptyWord else _) := hk
      by_cases hne : ks' = []
      · rw [ite_eq_left hne] at hk; exact absurd hk he0
      · rw [ite_eq_right hne] at hk; exact hk.2
    have hks := full ks hI
    rcases hpl : slotPlace m.dmem E c.worker with ⟨p1, p2, p3⟩
    have hH : (partSlot E M).slots.H c.worker m.dmem = [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)] := by
      show (if wordOf m.dmem (slotAddr E c.worker) 8 = emptyWord then [] else (slotPlace m.dmem E c.worker).blocks) = _
      rw [ite_eq_right he0, hpl]
      rfl
    rw [hH] at hh
    refine AllocGo.pad (k := 0) 3 st3 fun d' hd ↦ ?_
    have hWd : ∀ q, (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c q → d'.get? q = m.dmem.get? q := fun q hq ↦ (hd q (.inr (.inl hq))).trans (Wm b3.pm q hq)
    refine ⟨hMid _ _ hWd, ?_⟩
    rw [AllocGo]
    have pm' := Cl.agree b3.pm hd fun i hi ↦ cl.push_stk hi
    have b75 : Bd S k (RdNum True tb (PartRd E M)) (fun _ ↦ False) m 75 ⟨{ st3.data with dmem := d' }, st3.pc⟩ :=
      ⟨b3.pc, b3.rsp, b3.df, b3.rbp, b3.r12, b3.r14, ⟨pm'.stk, fun q hq ↦ pm'.fix q (hq.imp_right fun h ↦ .inr (h.resolve_left id)), pm'.top, pm'.ret⟩⟩
    have hwB : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ∀ q, InRange b.1 b.2 q → (partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c q := fun b hb q hq ↦ .inr ⟨b, by rw [hH]; exact hb, hq⟩
    have dis : ∀ b ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], ∀ b' ∈ [(p1, plBytes), (p2, rowsBytes), (p3, sumsBytes)], b.2 ≠ b'.2 → ∀ q, InRange b.1 b.2 q → ¬ InRange b'.1 b'.2 q := fun b hb b' hb' hne q h1 h2 ↦
      not_both_of_apart (hh.apart b hb b' hb' fun e ↦ hne (by rw [e])) (hh.each b hb).2.2.2.1 (hh.each b' hb').2.2.2.1 h1 h2
    have slt : Slt S (RdNum True tb (PartRd E M)) ((partSlot E M).slots.Wr ((partSlot E M).Wr fun _ _ ↦ False) m c) m [] (slotAddr E c.worker) p1 p2 p3 d' := by
      refine ⟨fun j hj ↦ (wordAt_congr' fun i hi ↦ hWd _ (hW _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_ofNat (by omega) (by decide)))).trans ((holds_words hks j hj).trans (by rw [hpl])),
        fun i hi ↦ by rw [hWd _ (hW _ (inRange_ofNat hi (by decide)))]; exact hslm i hi, hslw, fun q hq ↦ ⟨.inr (.inl (hW q hq)), cl.off q (.inr (.inl (hW q hq)))⟩, fun b hb ↦ ?_, ?_, by have := hks.2.2; rwa [hpl] at this⟩
      · obtain ⟨-, -, e3, e4, e5, e6⟩ := hh.each b hb
        refine ⟨fun i hi ↦ ?_, e5, fun q hq ↦ ⟨.inr (.inl (hwB b hb q hq)), .inl (hwB b hb q hq), cl.off q (.inr (.inl (hwB b hb q hq))), fun h ↦ hRW q h (hwB b hb q hq), fun h ↦ e6 q hq (.inr (.inl (.inl (sub72 q h))))⟩⟩
        rw [hWd _ (hwB b hb _ (inRange_ofNat hi (by omega)))]
        exact e3 i hi
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil]
        exact ⟨⟨dis (p1, plBytes) (by simp) (p2, rowsBytes) (by simp) (show 307200 ≠ 36864 by decide), dis (p1, plBytes) (by simp) (p3, sumsBytes) (by simp) (show 307200 ≠ 73728 by decide)⟩,
          dis (p2, rowsBytes) (by simp) (p3, sumsBytes) (by simp) (show 36864 ≠ 73728 by decide)⟩
    have smK : ∀ ks', (partSlot E M).After c.worker ks' m.dmem → SumsAt (layOf m p1 p2 p3) ((partSlot E M).val ks') m.dmem := fun ks' hk ↦ holds_sums (by rw [hpl]) (full ks' hk).2.1
    have sm0 : SumsAt (layOf m p1 p2 p3) ((partSlot E M).val ks) d' := fun n hn j hj ↦ by
      rw [← smK ks hI n hn j hj]
      unfold Lay.w
      refine wordAt_congr' fun i hi ↦ hWd _ (hwB (p3, sumsBytes) (by simp) _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_ofNat (show _ < 73728 by omega) (show 73728 ≤ 2 ^ 64 by decide)
    refine cl.body hp hpL h.call b75 slt (jin _ (Rm b75.pm)) hab rsi rdx bx3 (r133.trans w6) sm0 fun s5 pc5 rsp5 rg5 df5 sm5 same5 kp5 ↦ .done _ (.inr ⟨⟨fun q hq ↦ same5 q (fun hs ↦ hq (.inr (.inl hs))) fun b hb hi ↦ hq (.inl (hwB b hb q hi)), kp5⟩, ?_⟩)
    have hls : ∀ q, InRange (slotAddr E c.worker) 72 q → s5.data.dmem.get? q = d'.get? q := fun q hq ↦ same5 q (slt.rd q hq).2 fun b hb hi ↦ ((slt.blk b hb).2.2 q hi).2.2.2.2 hq
    refine claim_end (job := partJob E M vt (Host.addrOf (k + 0))) pc5 rsp5 rg5 df5 (fun j hj ↦ (wordAt_congr' fun i hi ↦ hls _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_ofNat (by omega) (by decide))).trans (slt.wd j hj))
      (fun i hi ↦ kp5 _ (slt.map i hi)) (fun i hi ↦ kp5 _ ((slt.blk (p3, sumsBytes) (by simp)).1 i hi)) slt.al (fun ks' hk ↦ ?_) (fun b hb ↦ .inl (by rw [hH]; exact hb)) (fun b hb ↦ by rwa [hH] at hb) ⟨_, sm5⟩
    rw [val_snoc]
    intro n hn j hj
    rw [tasks_congr _ (s' := (partSlot E M).val ks) (fun n hn ↦ qOf_inj fun j hj ↦ (smK ks' hk n hn j hj).symm.trans (smK ks hI n hn j hj)) n hn]
    exact sm5 n hn j hj

#guard_axioms partRuns

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
