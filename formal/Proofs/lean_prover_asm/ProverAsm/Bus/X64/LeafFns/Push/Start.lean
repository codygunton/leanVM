module

public import ProverAsm.Bus.X64.LeafFns.Push.State
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: the entry cut

`start`: the function is at its entry cut `e1 t`, `t` the coordinate's tag, the header and the constant known as their own loads.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base apart_of_disjoint)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk vblk)
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord)

public section

variable [Host] {rt : Runtime} {S Sf k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {c : Coord} {w : E} {pub : Nat} {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}

omit [Host] in
theorem tab0_byte : ∀ i (h : i < 8),
    Statement.Bus.reduceNibbles[i]'(by simp [Statement.Bus.reduceNibbles]; omega) = Sym.byteOf (BitVec.ofNat 64 tab0) i := by
  decide

omit [Host] in
theorem tab1_byte : ∀ i (h : i < 8),
    Statement.Bus.reduceNibbles[8 + i]'(by simp [Statement.Bus.reduceNibbles]; omega) = Sym.byteOf (BitVec.ofNat 64 tab1) i := by
  decide

/-- The regions after the frame. -/
@[expose] def rsP (m : MachineData) (t : Nat) : List Blk :=
  [(reg m .rcx, 24), (reg m .r8, 24), (reg m .rsi, 24), (reg m .rdi, sz t), (addrOf jtL, 28), (addrOf nibL, 16)]

theorem e0_regs (t : Nat) : (e0 t).regions (entryG m 112 labs) = (rspOf m - BitVec.ofNat 64 112, 120) :: rsP m t := by
  have low : ∀ r : Reg64, entryG m 112 labs r.idx = reg m r := fun r ↦
    (entryG_low (by cases r <;> decide)).trans (fixedG_reg m 112 r)
  have h17 : entryG m 112 labs 17 = rspOf m - BitVec.ofNat 64 112 := entryG_low (by decide)
  have h18 : entryG m 112 labs 18 = addrOf jtL := by unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  have h19 : entryG m 112 labs 19 = addrOf nibL := by unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  show [(entryG m 112 labs 17, 120), (entryG m 112 labs Reg64.rcx.idx, 24), (entryG m 112 labs Reg64.r8.idx, 24), (entryG m 112 labs Reg64.rsi.idx, 24),
    (entryG m 112 labs Reg64.rdi.idx, sz t), (entryG m 112 labs 18, 28), (entryG m 112 labs 19, 16)] = _
  rw [h17, h18, h19, low, low, low, low]
  rfl

theorem e0_base (t : Nat) {r : Nat} {b : BitVec 64} {n : Nat} (h : (rsP m t)[r]? = some (b, n)) :
    ((e0 t).envAt k (entryG m 112 labs) m).base (r + 1) = b :=
  Env.base_eq (n := n) (show ((e0 t).regions (entryG m 112 labs))[r + 1]? = _ by rw [e0_regs]; exact h)

/-- **The entry.** -/
theorem start (h : PushTermsPre rt S σ c w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m (vblk tp 48 cap) r0) inputs) :
    AtO (pm rt Sf σ m (vblk tp 48 cap) r0) k 7 [1, 2] (e1 (tagC c)) (fun _ ↦ vblk tp 48 cap) (fun _ d ↦ Arr d tp ts) (entryG m 112 labs) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨-, -, hc, hcn, hin, hw, -, -, ht, hcap, -, hk, htab, -, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  obtain ⟨hle, -, -, -, -, -, ha⟩ := terms_arr ht hcap
  have hz := sz_le (tagC c)
  have cr : ∀ a, InRange (reg m .rdi) (sz (tagC c)) a → inputs a ∧ (m.dmem.get? a).isSome := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    rw [← csize_eq] at hi
    exact ⟨inputs_of_needed hin fun _ hd ↦ TCoordAt.mapped hd i hi, TCoordAt.mapped hc i hi⟩
  have nr : ∀ r ∈ [(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)], NoWrap r.1 r.2 := fun r hr ↦ (h1 r (List.mem_append_left _ hr)).1.1
  have nt : ∀ r ∈ pushTermsRodata, NoWrap r.1 r.2 := fun r hr ↦ (h3 r hr).1.1
  -- a byte that the call only reads
  have rb : ∀ {a}, RO (pm rt Sf σ m (vblk tp 48 cap) r0) a → (m.dmem.get? a).isSome ∧ ¬ (pm rt Sf σ m (vblk tp 48 cap) r0).Src a ∧
      ¬ scratchRet m Sf a ∧ ¬ InRange (reg m .rcx) 24 a ∧ ¬ InRange (reg m .r8) 24 a := fun {a} ⟨b1, b2, b3, b4⟩ ↦
    ⟨b1, b2, b4, fun hx ↦ b3 (.inr ⟨(reg m .rcx, 24), .head _, hx⟩), fun hx ↦ b3 (.inr ⟨(reg m .r8, 24), .tail _ (.head _), hx⟩)⟩
  have rd : ∀ j b, (rsP m (tagC c))[j]? = some b → 2 ≤ j → ∀ a, InRange b.1 b.2 a → RO (pm rt Sf σ m (vblk tp 48 cap) r0) a := fun j b hj h2j a ha ↦ by
    match j, hj with
    | 2, hj => cases hj; exact F.w a ha
    | 3, hj => cases hj; exact F.c a (cr a ha).1 (cr a ha).2
    | 4, hj => cases hj; exact F.ro (addrOf jtL, 28) (.tail _ (.head _)) a ha
    | 5, hj => cases hj; exact F.ro (addrOf nibL, 16) (.head _) a ha
  have wlb : ∀ b ∈ wlP m, ∀ a, InRange b.1 b.2 a → (m.dmem.get? a).isSome ∧ ¬ (pm rt Sf σ m (vblk tp 48 cap) r0).Src a ∧ ¬ scratchRet m Sf a := fun b hb a ha ↦
    ⟨(F.ok.wl a ⟨b, hb, ha⟩).1, (F.ok.wl a ⟨b, hb, ha⟩).2.1, (F.ok.wl a ⟨b, hb, ha⟩).2.2.1⟩
  have pck : ∀ a, InRange (reg m .rcx) 24 a → ¬ InRange (reg m .r8) 24 a := fun a ↦ by
    have hp := (List.pairwise_append.mp h2).1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    exact ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte (b := (reg m .rcx, 24)) (b' := (reg m .r8, 24)) (nr _ (.head _)) (nr _ (.tail _ (.tail _ (.head _)))) hp.1.2
  have hA0 := AtO.begin (z := pm rt Sf σ m (vblk tp 48 cap) r0) (k := k) (rest := rest (tagC c)) (labs := labs) (lw := nibW) (ret := 0) (ro := [3, 4, 5, 6]) (wr := [1, 2])
    (bd := bd) (P := fun _ d ↦ Arr d tp ts) (Rs := rsP m (tagC c)) F.ok (e0_regs (tagC c)) (fun b hb ↦ ?_) (fun i j b b' hi hj hr hne a ha ha' ↦ ?_) (fun wd hwd i hi ↦ ?_)
    (fun q hq ↦ ?_) (fun r hr ↦ ?_) fun d' hd ↦ arr_keep hle ha hd
  · have hA1 := AtO.learn hA0 [⟨4, 0, 8, .lit (tagC c)⟩] fun wd hwd ↦ by
      obtain rfl := List.mem_singleton.mp hwd
      refine ⟨rfl, ?_⟩
      show UsizeAt m.dmem (off (((e0 (tagC c)).envAt k (entryG m 112 labs) m).base (3 + 1)) 0) (BitVec.ofNat 64 (tagC c)).toNat
      rw [e0_base (r := 3) (tagC c) rfl, show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := tag_lt c; omega)]
      exact tag_word hc
    have r1 : ((e0 (tagC c)).regions (entryG m 112 labs))[1]? = some (reg m .rcx, 24) := by rw [e0_regs]; rfl
    have r2 : ((e0 (tagC c)).regions (entryG m 112 labs))[2]? = some (reg m .r8, 24) := by rw [e0_regs]; rfl
    exact AtO.learnLd (AtO.learnLd hA1 r1 (os := [0, 8, 16]) (by decide)) r2 (os := [0, 8, 16]) (by decide)
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
    rcases Nat.lt_or_ge j 2 with h2j | h2j
    · have hbw : b ∈ wlP m := by
        interval_cases j
        · cases hj; exact .head _
        · cases hj; exact .tail _ (.head _)
      refine ⟨?_, ?_, wlb b hbw⟩ <;> interval_cases j <;> cases hj
      · exact (by decide : 0 < 24)
      · exact (by decide : 0 < 24)
      · exact nr _ (.head _)
      · exact nr _ (.tail _ (.tail _ (.head _)))
    · refine ⟨?_, ?_, fun a ha ↦ ⟨(rb (rd j b hj h2j a ha)).1, (rb (rd j b hj h2j a ha)).2.1, (rb (rd j b hj h2j a ha)).2.2.1⟩⟩
      · match j, hj with
        | 2, hj => cases hj; exact (by decide : 0 < 24)
        | 3, hj => cases hj; exact Nat.lt_of_lt_of_le (by decide : 0 < 8) hz.1
        | 4, hj => cases hj; exact (by decide : 0 < 28)
        | 5, hj => cases hj; exact (by decide : 0 < 16)
      · match j, hj with
        | 2, hj => cases hj; exact nr _ (.tail _ (.head _))
        | 3, hj => cases hj; show (reg m .rdi).toNat + sz _ ≤ _; have : (reg m .rdi).toNat + 32 ≤ 2 ^ 64 := hcn; omega
        | 4, hj => cases hj; exact nt (addrOf jtL, 28) (.tail _ (.head _))
        | 5, hj => cases hj; exact nt (addrOf nibL, 16) (.head _)
  · have hi2 : i < 2 := by
      have hl := (List.getElem?_eq_some_iff.mp hi).1
      have hl : i < 6 := hl
      by_contra hc
      exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rcases Nat.lt_or_ge j 2 with h2j | h2j
    · interval_cases i <;> interval_cases j
      · exact hne rfl
      · cases hi; cases hj; exact pck a ha ha'
      · cases hi; cases hj; exact pck a ha' ha
      · exact hne rfl
    · have := rb (rd j b' hj h2j a ha')
      interval_cases i
      · cases hi; exact this.2.2.2.1 ha
      · cases hi; exact this.2.2.2.2 ha
  · have hb : ((e0 (tagC c)).envAt k (entryG m 112 labs) m).base 6 = addrOf nibL := e0_base (r := 5) (tagC c) rfl
    have ht := htab.1
    simp only [nibW, List.mem_cons, List.not_mem_nil, or_false] at hwd
    rcases hwd with rfl | rfl <;> simp only at hi
    · show m.dmem.get? (((e0 (tagC c)).envAt k (entryG m 112 labs) m).base 6 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb, Nat.zero_add]
      exact (ht i (by simp [pushTermsTable, Statement.Bus.reduceNibbles]; omega)).trans (congrArg some (tab0_byte i hi))
    · show m.dmem.get? (((e0 (tagC c)).envAt k (entryG m 112 labs) m).base 6 + BitVec.ofNat 64 (8 + i)) = _
      rw [hb]
      exact (ht (8 + i) (by simp [pushTermsTable, Statement.Bus.reduceNibbles]; omega)).trans (congrArg some (tab1_byte i hi))
  · obtain rfl := List.mem_singleton.mp hq
    refine align_ok (e := 4) (b := addrOf nibL) (e0_base (r := 5) (tagC c) rfl) (by decide) ?_
    rw [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mod_eq_zero htab.2)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by decide, _, rfl, .head _⟩
    · exact ⟨by decide, _, rfl, .tail _ (.head _)⟩

end

end ProverAsm.Bus.X64.LeafFns.Push
