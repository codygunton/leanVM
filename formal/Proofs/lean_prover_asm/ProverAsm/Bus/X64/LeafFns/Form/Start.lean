module

public import ProverAsm.Bus.X64.LeafFns.Form.State
public import ProverAsm.Bus.X64.LeafFns.Push.Start
public import ProverAsm.Bus.X64.LeafFns.Jump
import all ProverAsm.Bus.X64.LeafFns.Form.Cuts
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form`: the entry cut and the jump

`start`: the function is at its entry cut `e1 t`, `t` the coordinate's tag, the form's words known as their own loads. `jump`: from there to the arm of the tag.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk vblk blks inRegions_append)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord BusForm)
open ProverAsm.Bus.X64.Balance (toLC coordAt_toLC)
open ProverAsm.Bus.X64.Balance.Steps (limbW e_usize)
open ProverAsm.Bus.X64.LeafFns.Push (RO tab0_byte tab1_byte inputs_of_needed csize_eq tag_word sz_le)
open ProverAsm.Bus.X64.LeafFns.Add (ofNat_toNat_lt)
open ProverX64V3Clmul.Bus.LeafAccumulateForm

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sf k : Nat} {σ : RtState} {m : MachineData} {r0 : List Blk}
  {c : Coord} {w : E} {base : Nat} {f : BusForm} {h : Hd} {pp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}

/-- The regions after the frame. -/
@[expose] def rsF (m : MachineData) (t : Nat) : List Blk :=
  [(reg m .rcx, 72), (reg m .rsi, 24), (reg m .rdi, sz t), (addrOf jtL, 28), (addrOf nibL, 16)]

theorem e0_regs (t : Nat) : (e0 t).regions (entryG m 80 labs) = (rspOf m - BitVec.ofNat 64 80, 88) :: rsF m t := by
  have low : ∀ r : Reg64, entryG m 80 labs r.idx = reg m r := fun r ↦
    (entryG_low (by cases r <;> decide)).trans (fixedG_reg m 80 r)
  have h17 : entryG m 80 labs 17 = rspOf m - BitVec.ofNat 64 80 := entryG_low (by decide)
  have h18 : entryG m 80 labs 18 = addrOf jtL := by unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  have h19 : entryG m 80 labs 19 = addrOf nibL := by unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  show [(entryG m 80 labs 17, 88), (entryG m 80 labs Reg64.rcx.idx, 72), (entryG m 80 labs Reg64.rsi.idx, 24),
    (entryG m 80 labs Reg64.rdi.idx, sz t), (entryG m 80 labs 18, 28), (entryG m 80 labs 19, 16)] = _
  rw [h17, h18, h19, low, low, low]
  rfl

theorem e0_base (t : Nat) {r : Nat} {b : BitVec 64} {n : Nat} (h : (rsF m t)[r]? = some (b, n)) :
    ((e0 t).envAt k (entryG m 80 labs) m).base (r + 1) = b :=
  Env.base_eq (n := n) (show ((e0 t).regions (entryG m 80 labs))[r + 1]? = _ by rw [e0_regs]; exact h)

/-- What the buffers hold. -/
@[expose] def Bufs (h : Hd) (pp : BitVec 64) (f : BusForm) (d : DataMem) : Prop := Es d h.cp f.coeffs ∧ Prs d pp f.prods

/-- **The entry.** -/
theorem start (hpre : AccumulatePre rt S σ c w base f pp cap inputs m) (hnw : NoWrap (reg m .rdi) 32) (hF : FormAt m.dmem (reg m .rcx) h pp cap f)
    (F : Fy (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs) :
    AtO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (e1 (tagC c)) (fun _ ↦ vblk pp 40 cap ++ vblk h.cp 24 h.n) (fun _ d ↦ Bufs h pp f d)
      (entryG m 80 labs) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨-, -, hc, hin, hw, -, -, -, -, -, -, -, htab, -, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hpre
  have hz := sz_le (tagC c)
  have hc' := coordAt_toLC c hc
  have cr : ∀ a, InRange (reg m .rdi) (sz (tagC c)) a → inputs a ∧ (m.dmem.get? a).isSome := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    have hi : i < Push.csize (toLC c) := by rw [csize_eq]; exact hi
    exact ⟨inputs_of_needed (fun d hd ↦ coordAt_toLC c (hin d hd)) fun _ hd ↦ Push.TCoordAt.mapped hd i hi, Push.TCoordAt.mapped hc' i hi⟩
  have nr : ∀ r ∈ [(reg m .rcx, 72), (reg m .rsi, 24)], NoWrap r.1 r.2 := fun r hr ↦
    (h1 r (List.mem_append_left _ (List.mem_append_left _ hr))).1.1
  have nt : ∀ r ∈ accumulateRodata, NoWrap r.1 r.2 := fun r hr ↦ (h3 r hr).1.1
  have rb : ∀ {a}, RO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) a → (m.dmem.get? a).isSome ∧
      ¬ (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Src a ∧ ¬ scratchRet m Sf a ∧ ¬ InRange (reg m .rcx) 72 a := fun {a} ⟨b1, b2, b3, b4⟩ ↦
    ⟨b1, b2, b4, fun hx ↦ b3 (.inr ⟨(reg m .rcx, 72), .head _, hx⟩)⟩
  have rd : ∀ j b, (rsF m (tagC c))[j]? = some b → 1 ≤ j → ∀ a, InRange b.1 b.2 a → RO (pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) a := fun j b hj h1j a ha ↦ by
    match j, hj with
    | 1, hj => cases hj; exact F.w a ha
    | 2, hj => cases hj; exact F.c a (cr a ha).1 (cr a ha).2
    | 3, hj => cases hj; exact F.ro (addrOf jtL, 28) (.tail _ (.head _)) a ha
    | 4, hj => cases hj; exact F.ro (addrOf nibL, 16) (.head _) a ha
  have hA0 := AtO.begin (z := pa rt Sf σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) (k := k) (rest := rest (tagC c)) (labs := labs) (lw := nibW) (ret := 0) (ro := [2, 3, 4, 5]) (wr := [1])
    (bd := bd) (P := fun _ d ↦ Bufs h pp f d) (Rs := rsF m (tagC c)) F.ok (e0_regs (tagC c)) (fun b hb ↦ ?_) (fun i j b b' hi hj hr hne a ha ha' ↦ ?_) (fun wd hwd i hi ↦ ?_)
    (fun q hq ↦ ?_) (fun r hr ↦ ?_) fun d' hd ↦
      ⟨es_keep hF.hd.size hF.es fun a ha ↦ hd a (inRegions_append.mpr (.inr ha)), prs_keep hF.buf.le hF.prs fun a ha ↦ hd a (inRegions_append.mpr (.inl ha))⟩
  · have hA1 := AtO.learn hA0 [⟨3, 0, 8, .lit (tagC c)⟩] fun wd hwd ↦ by
      obtain rfl := List.mem_singleton.mp hwd
      refine ⟨rfl, ?_⟩
      show UsizeAt m.dmem (off (((e0 (tagC c)).envAt k (entryG m 80 labs) m).base (2 + 1)) 0) (BitVec.ofNat 64 (tagC c)).toNat
      rw [e0_base (r := 2) (tagC c) rfl, show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := Push.tag_lt (toLC c); unfold tagC; omega)]
      exact tag_word hc'
    have r1 : ((e0 (tagC c)).regions (entryG m 80 labs))[1]? = some (reg m .rcx, 72) := by rw [e0_regs]; rfl
    exact AtO.learnLd hA1 r1 (os := fo) (by decide)
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
    rcases Nat.eq_zero_or_pos j with rfl | h1j
    · cases hj
      have hwl := F.ok.wl
      exact ⟨Nat.succ_pos _, nr _ (.head _), fun a ha ↦ ⟨(hwl a ⟨_, .head _, ha⟩).1, (hwl a ⟨_, .head _, ha⟩).2.1, (hwl a ⟨_, .head _, ha⟩).2.2.1⟩⟩
    · refine ⟨?_, ?_, fun a ha ↦ ⟨(rb (rd j b hj h1j a ha)).1, (rb (rd j b hj h1j a ha)).2.1, (rb (rd j b hj h1j a ha)).2.2.1⟩⟩
      · match j, hj with
        | 1, hj => cases hj; exact Nat.succ_pos _
        | 2, hj => cases hj; exact Nat.lt_of_lt_of_le (by decide : 0 < 8) hz.1
        | 3, hj => cases hj; exact Nat.succ_pos _
        | 4, hj => cases hj; exact Nat.succ_pos _
      · match j, hj with
        | 1, hj => cases hj; exact nr _ (.tail _ (.head _))
        | 2, hj =>
          cases hj
          show (reg m .rdi).toNat + Push.sz _ ≤ _
          have : (reg m .rdi).toNat + 32 ≤ 2 ^ 64 := hnw
          omega
        | 3, hj => cases hj; exact nt (addrOf jtL, 28) (.tail _ (.head _))
        | 4, hj => cases hj; exact nt (addrOf nibL, 16) (.head _)
  · have hi0 : i = 0 := by
      have hl := (List.getElem?_eq_some_iff.mp hi).1
      have hl : i < 5 := hl
      by_contra hc
      exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    subst hi0
    cases hi
    exact (rb (rd j b' hj (by omega) a ha')).2.2.2 ha
  · have hb : ((e0 (tagC c)).envAt k (entryG m 80 labs) m).base 5 = addrOf nibL := e0_base (r := 4) (tagC c) rfl
    have ht := htab.1
    simp only [nibW, List.mem_cons, List.not_mem_nil, or_false] at hwd
    rcases hwd with rfl | rfl <;> simp only at hi
    · show m.dmem.get? (((e0 (tagC c)).envAt k (entryG m 80 labs) m).base 5 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb, Nat.zero_add]
      exact (ht i (by simp [accumulateTable, Statement.Bus.reduceNibbles]; omega)).trans (congrArg some (tab0_byte i hi))
    · show m.dmem.get? (((e0 (tagC c)).envAt k (entryG m 80 labs) m).base 5 + BitVec.ofNat 64 (8 + i)) = _
      rw [hb]
      exact (ht (8 + i) (by simp [accumulateTable, Statement.Bus.reduceNibbles]; omega)).trans (congrArg some (tab1_byte i hi))
  · have hb0 : ((e0 (tagC c)).envAt k (entryG m 80 labs) m).base 0 = rspOf m - BitVec.ofNat 64 80 :=
      Env.base_eq (show ((e0 (tagC c)).regions (entryG m 80 labs))[0]? = _ by rw [e0_regs]; rfl)
    have hal : (rspOf m - BitVec.ofNat 64 80).toNat % 16 = 8 := F.ok.al
    obtain ⟨s1, s2, s3, s4⟩ := F.ok.stack
    have s2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := s2
    have s3 : 80 ≤ Sf := s3
    have s1 : Sf ≤ (rspOf m).toNat := s1
    have s4 : (rspOf m - BitVec.ofNat 64 80).toNat = (rspOf m).toNat - 80 := s4
    simp only [bd, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine align_ok (e := 4) (b := addrOf nibL) (e0_base (r := 4) (tagC c) rfl) (by decide) ?_
      rw [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mod_eq_zero htab.2)
    · refine align_ok (e := 4) hb0 (by decide) ?_
      have e : (off (rspOf m - BitVec.ofNat 64 80) 8).toNat = (rspOf m - BitVec.ofNat 64 80).toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [e]
      omega
    · refine align_ok (e := 4) hb0 (by decide) ?_
      have e : (off (rspOf m - BitVec.ofNat 64 80) 24).toNat = (rspOf m - BitVec.ofNat 64 80).toNat + 24 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [e]
      omega
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨by decide, _, rfl, .head _⟩

/-! ## The jump -/

/-- The form's ghosts, loaded. -/
theorem hdr_ghosts {d : DataMem} {env : Env} (hm : env.mem0 = d) (b1 : env.base 1 = reg m .rcx) (hF : FormAt d (reg m .rcx) h pp cap f) :
    HdF h pp cap f (gOf σE env) d ∧ blF h (gOf σE env) = vblk pp 40 cap ++ vblk h.cp 24 h.n := by
  subst hm
  have lw : ∀ {o v}, UsizeAt env.mem0 (off (reg m .rcx) o) v → (Sym.load 1 o 8).eval env = BitVec.ofNat 64 v := fun hu ↦ load_usize (by rw [b1]; exact hu)
  have z : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have g30 : gOf σE env 30 = BitVec.ofNat 64 cap := lw hF.w3
  have g40 : gOf σE env 40 = pp := (lw hF.w4).trans (z _)
  have hct : (BitVec.ofNat 64 cap).toNat = cap := ofNat_toNat_lt (by have := hF.buf.lt; omega)
  have hk : ∀ l < 3, UsizeAt env.mem0 (off (reg m .rcx) (48 + 8 * l)) (limbW f.constant l) := fun l hl ↦ by
    have := e_usize hF.k hl
    rwa [Push.off_off] at this
  refine ⟨⟨hF.hd, by rw [g30, g40, hct]; exact hF.buf, lw (o := 0) (by rw [show off (reg m .rcx) 0 = reg m .rcx from BitVec.add_zero _]; exact hF.w0), (lw hF.w1).trans (z _), lw hF.w2, lw hF.w5,
    fun l hl ↦ ?_, hF.es, by rw [g40]; exact hF.prs, fun e ↦ ⟨g40, by rw [g30, hct] at e; exact e⟩⟩, ?_⟩
  · interval_cases l
    · exact lw (hk 0 (by decide))
    · exact lw (hk 1 (by decide))
    · exact lw (hk 2 (by decide))
  · unfold blF
    rw [g30, g40, hct]

/-- The tags of the coordinates that the function takes. -/
@[expose] def Tg (t : Nat) : Prop := t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6

theorem jt_target {t : Nat} (hp : Placed code k) (ht : Tg t) : Kraken.label! (accumulateFormArms.getD t "") = Host.addrOf (k + armI t) := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact hp.label (j := 15) rfl
  · exact hp.label (j := 155) rfl
  · exact hp.label (j := 67) rfl
  · exact hp.label (j := 109) rfl
  · exact hp.label (j := 50) rfl

/-- The edge of the jump. -/
theorem jump_edge {t : Nat} {st1 : MachineState} {Sy : SState} (hp : Placed code k) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok) (ht : Tg t)
    (hF : FormAt m.dmem (reg m .rcx) h pp cap f) (hjt : ProverX64V3Clmul.Shim.RelJtAt m.dmem accumulateFormJT accumulateFormArms)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (e1 t) (fun _ ↦ vblk pp 40 cap ++ vblk h.cp 24 h.n) (fun _ d ↦ Bufs h pp f d) (entryG m 80 labs)
      ⟨m, Host.addrOf k⟩) (hm : Match ((e1 t).envAt k (entryG m 80 labs) m) Sy st1.data)
    (hpc : Stop.Ok ((e1 t).envAt k (entryG m 80 labs) m) k st1 (.jmpAt (.bin .add .W64 (.label jtL) (.un (.sext .W32) .W64 (.load 4 (4 * t) 4)))))
    (hck : eg (e1 t) (arm t) σE Sy [(0, 0, 80)] = true) :
    ∃ g, AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm t) (blF h) (HdF h pp cap f) g st1 := by
  simp only [eg, Bool.and_eq_true] at hck
  have b1 : ((e1 t).envAt k (entryG m 80 labs) m).base 1 = reg m .rcx := e0_base (r := 0) t rfl
  have b4 : ((e1 t).envAt k (entryG m 80 labs) m).base 4 = addrOf jtL := e0_base (r := 3) t rfl
  obtain ⟨hH, hb⟩ := hdr_ghosts (env := (e1 t).envAt k (entryG m 80 labs) m) rfl b1 hF
  have ht7 : t < 7 := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpc' : st1.pc = Host.addrOf (k + (arm t).i) :=
    (hpc.trans (jump_to (j := t) (o := 4 * t) (env := (e1 t).envAt k (entryG m 80 labs) m) hjt ht7 (by omega) rfl b4)).trans (jt_target hp ht)
  refine ⟨_, AtO.edge (bl' := blF h) (P' := HdF h pp cap f) C hA hm hpc' hck.1 hck.2 fun σ' H ↦ ?_⟩
  show HeldO _ (blF h (gOf σE _)) [] _ σ' _
  rw [hb]
  refine H.move .rfl opIn_nil fun d hd ↦ ?_
  obtain ⟨h1, h2⟩ : Bufs h pp f d := H.box d hd
  have g40 : gOf σE ((e1 t).envAt k (entryG m 80 labs) m) 40 = pp := by
    have := load_usize (env := (e1 t).envAt k (entryG m 80 labs) m) (r := 1) (off := 32) (by rw [b1]; exact hF.w4)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  exact { hH with es := h1, prs := by rw [g40]; exact h2 }

/-- **The jump**: from the entry to the arm of the tag. -/
theorem jump {t : Nat} (hp : Placed code k) (C : (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0).Ok) (ht : Tg t)
    (hF : FormAt m.dmem (reg m .rcx) h pp cap f) (hjt : ProverX64V3Clmul.Shim.RelJtAt m.dmem accumulateFormJT accumulateFormArms)
    (hA : AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (e1 t) (fun _ ↦ vblk pp 40 cap ++ vblk h.cp 24 h.n) (fun _ d ↦ Bufs h pp f d) (entryG m 80 labs)
      ⟨m, Host.addrOf k⟩) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g, AtO (pa rt S σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) k 6 [1] (arm t) (blF h) (HdF h pp cap f) g st1)
      ⟨m, Host.addrOf k⟩ := by
  have hk' := ckJ
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k6⟩ := hk'
  have go := fun st1 Sy hm hpc hck ↦ jump_edge (st1 := st1) (Sy := Sy) hp C ht hF hjt hA hm hpc hck
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE0 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (go _ _ hm hpc k0), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE1 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (go _ _ hm hpc k1), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE2 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (go _ _ hm hpc k2), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE3 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (go _ _ hm hpc k3), trivial⟩
  · exact At2.walk hp hA (cuts := cuts) (jt := J) wE6 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (go _ _ hm hpc k6), trivial⟩

end

#guard_axioms start
#guard_axioms jump

end ProverAsm.Bus.X64.LeafFns.Form
