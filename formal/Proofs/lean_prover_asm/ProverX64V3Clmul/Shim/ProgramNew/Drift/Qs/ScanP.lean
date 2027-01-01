module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Head

/-!
# `quicksort`: a partition's scan

Both partitions scan `cur` the same way; the lemmas here are over the cuts of either (`side`). A segment
(`ps`) ends at the entry `t`, first the pivot's place, then `n`. An entry (`pi`) is stored to its slot
(`st`), left or right, until the segment's end (`jn`); there the pivot is stored (`pv`), and the scan goes
on to `n`, or, at `n`, `memcpy` copies the left part to `cur`'s start (`cl`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-- No entries, anywhere. -/
theorem elems_nil {d : DataMem} {a : BitVec 64} : ElemsAt EntAt 32 d a [] := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The ghosts a scan's facts read, but the slots'. -/
def scanJ : List Nat := [20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 34]

/-- Those the pivot's store keeps. -/
def keepJ : List Nat := [20, 21, 22, 23, 24, 27, 28, 34]

/-! ## The facts -/

section
variable (side : Bool) (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat)
  (A cur B : List Ent)

/-- A segment's head, the segment to entry `t`. -/
def PPs (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp i X Y, Scan side m0 xs rm L A cur B pp i i t X Y g ∧ ScanM m0 d.dmem A cur B X Y

/-- At entry `i` of it, the segment's end's address at ghost 33. -/
def PPi (t i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < t ∧ ∃ pp X Y, Scan side m0 xs rm L A cur B pp i i t X Y g ∧ ScanM m0 d.dmem A cur B X Y ∧
    g 33 = Vo m0 (32 * (A.length + t))

/-- At its store, the slot at ghost 37, the carry the comparison's. -/
def PSt (t i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < t ∧ ∃ pp X Y b, Scan side m0 xs rm L A cur B pp i (i + 1) t X Y g ∧ ScanM m0 d.dmem A cur B X Y ∧
    g 33 = Vo m0 (32 * (A.length + t)) ∧ d.status.cf = (b != side) ∧
      g 37 = To m0 (32 * slot b cur.length X Y)

/-- At the segment's end. -/
def PJn (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp X Y, Scan side m0 xs rm L A cur B pp t t t X Y g ∧ ScanM m0 d.dmem A cur B X Y

/-- At the pivot's store. -/
def PPv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp X Y, Scan side m0 xs rm L A cur B pp pp pp pp X Y g ∧ ScanM m0 d.dmem A cur B X Y ∧
    g 37 = To m0 (32 * slot side cur.length X Y)

/-- After `memcpy` of the left part. -/
def PCl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp X Y, Two side m0 xs rm L A cur B pp X Y g ∧ Back m0 d.dmem cur.length A X Y B 0

end

section
variable {side : Bool} {m0 : MachineData} {xs : List Ent} {rm : List (BitVec 64 × Nat)} {L : Nat}
  {A cur B : List Ent} {pp i b t : Nat} {X Y : List Ent} {g g' : Nat → BitVec 64}

/-- The scan's facts read twelve ghosts. -/
theorem Scan.ghost (h : Scan side m0 xs rm L A cur B pp i b t X Y g) (hl : LoopC m0 xs rm L A cur B g')
    (hp : Piv m0 A cur pp g') (e29 : g' 29 = g 29) (e30 : g' 30 = g 30) (e31 : g' 31 = g 31)
    (e32 : g' 32 = g 32) (e34 : g' 34 = g 34) : Scan side m0 xs rm L A cur B pp i b t X Y g' where
  loop := hl
  piv := hp
  bytes := by rw [e34]; exact h.bytes
  adr := by rw [e30]; exact h.adr
  back := by rw [e31]; exact h.back
  cnt := by rw [e32]; exact h.cnt
  tgt := by rw [e29]; exact h.tgt
  le := h.le
  ph := h.ph
  sum := h.sum
  perm := h.perm

theorem Scan.tn (h : Scan side m0 xs rm L A cur B pp i b t X Y g) : t ≤ cur.length := by
  have := h.piv.lt
  rcases h.ph with h | h <;> omega

/-- The pivot is not read in a segment. -/
theorem Scan.ne (h : Scan side m0 xs rm L A cur B pp i b t X Y g) (hi : i < t) : i ≠ pp := by
  rcases h.ph with h | h <;> omega

/-- The segment's end's address. -/
theorem Scan.seg (h : Scan side m0 xs rm L A cur B pp i b t X Y g) :
    BinOp.apply .add .W64 (g 20) (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 5)) =
      Vo m0 (32 * (A.length + t)) := by
  rw [shN h.tgt, h.loop.adr]
  exact addR (by omega)

/-- **One entry read**: `i` to `i + 1`, the entry stored left (`c`) or right. -/
theorem Scan.next (h : Scan side m0 xs rm L A cur B pp i b t X Y g) (hi : i < cur.length) {t' : Nat} (c : Bool)
    (hl : LoopC m0 xs rm L A cur B g') (hp : Piv m0 A cur pp g')
    (e29 : (g' 29).toNat = t') (e30 : g' 30 = Vo m0 (32 * (A.length + (i + 1))))
    (e31 : g' 31 = To m0 (32 * (cur.length - (i + 1))))
    (e32 : (g' 32).toNat = X.length + if c = true then 1 else 0) (e34 : g' 34 = g 34) (hle : i + 1 ≤ t')
    (hph : t' = pp ∨ t' = cur.length ∧ pp < i + 1 ∧
      1 ≤ (pside side (addX c cur[i] X) (addY c cur[i] Y)).length) :
    Scan side m0 xs rm L A cur B pp (i + 1) (i + 1) t' (addX c cur[i] X) (addY c cur[i] Y) g' where
  loop := hl
  piv := hp
  bytes := by rw [e34]; exact h.bytes
  adr := e30
  back := e31
  cnt := by rw [e32, addX_len]
  tgt := e29
  le := hle
  ph := hph
  sum := by rw [add_sum, h.sum]
  perm := add_perm hi h.perm

/-- A part only grows. -/
theorem pside_mono (c : Bool) (z : Ent) : (pside side X Y).length ≤ (pside side (addX c z X) (addY c z Y)).length := by
  cases side <;> cases c <;> simp [pside, addX, addY]

/-- The pivot's part grows by it. -/
theorem pside_own (z : Ent) : 1 ≤ (pside side (addX side z X) (addY side z Y)).length := by
  cases side <;> simp [pside, addX, addY]

end

/-! ## The leaves -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {g : Nat → BitVec 64} {st s : MachineState}
  {side : Bool} {C D : Cut2} {ws : List (Nat × Nat)} {al alC : List (Sym × Nat × Int)} {Sy : SState}
  {σ' : List (Nat × Sym)} {p t i : Nat}

/-- A window's region at a cut. -/
theorem WCut.reg (h : WCut C ws al) {d : MachineData} {r j n : Nat} (hj : ws[r]? = some (j, n)) :
    (C.envAt k g d).regions[r + 2]? = some (g j, n) := by
  show (C.regions g)[r + 2]? = _
  rw [Cut.regions_get, h.rs, List.getElem?_append_right (show rs0.length ≤ r + 2 from Nat.le_add_left 2 r)]
  show Option.map _ ws[r + 2 - 2]? = _
  rw [Nat.add_sub_cancel, hj]
  rfl

/-- Two addresses of the slice compare as their offsets. -/
theorem v_ult (hb : Base rt S σ xs rm m0) {a b : Nat} (ha : a ≤ 32 * xs.length) (hb' : b ≤ 32 * xs.length) :
    CmpOp.apply .ult .W64 (Vo m0 a) (Vo m0 b) = decide (a < b) := by
  rw [ultN (v_toNat hb ha) (v_toNat hb hb')]
  exact decide_eq_decide.mpr (by omega)

/-- The memory of a scan across a leaf that writes only the frame. -/
theorem sm_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C P g st)
    (hcA : Kit.FrameCut F C) (hm : Match (C.envAt k g st.data) Sy s.data) (hw : writesWithin Sy limF = true)
    (hl : A.length + cur.length + B.length = xs.length) {X Y : List Ent} (hs : X.length + Y.length ≤ cur.length)
    (h : ScanM m0 st.data.dmem A cur B X Y) : ScanM m0 s.data.dmem A cur B X Y := by
  have kT : ∀ o < 32 * cur.length, s.data.dmem.get? (To m0 o) = st.data.dmem.get? (To m0 o) := fun o ho =>
    vs_frame hb hS hA hcA hm hw (t_vs hb (by omega))
  exact ⟨sl_leaf hb hS hA hcA hm hw hl h.1, elems_keep h.2.1 fun j _ h2 => kT j (by omega),
    elems_keep h.2.2 fun j _ h2 => kT j (by omega)⟩

/-- **The entry (region 2) stored to its slot** (region 3). -/
theorem put_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C P g st)
    (hC : WCut C [(30, 32), (37, 32)] al) (hm : Match (C.envAt k g st.data) Sy s.data)
    (hw : writesWithin Sy lim3 = true ∧ EntFrom 3 0 2 Sy = true)
    (hl : A.length + cur.length + B.length = xs.length) {X Y : List Ent} (hs : X.length + Y.length = i)
    (hi : i < cur.length) {b : Bool} (e30 : g 30 = Vo m0 (32 * (A.length + i)))
    (e37 : g 37 = To m0 (32 * slot b cur.length X Y)) (h : ScanM m0 st.data.dmem A cur B X Y) :
    ScanM m0 s.data.dmem A cur B (addX b cur[i] X) (addY b cur[i] Y) := by
  refine h.put hb hl (by omega) (by omega) b (fun a ha hout => ?_) ?_
  · exact vs_kept1 hb hS hA hC.frame (r := 3) (j := 37) (n := 32) (by rw [hC.rs]; rfl) hm hw.1 ha
      (by rw [e37]; exact hout)
  · have he : EntAt st.data.dmem (g 30) cur[i] := by
      rw [e30, Nat.mul_add]; exact elems_get h.1.2.1 hi
    have := ent_leaf hm (r := 3) (r' := 2) (q := 0) (n := 32) (hC.reg (r := 1) rfl) (by decide)
      (hC.reg (r := 0) rfl) hw.2 he
    rwa [at_zero, e37] at this

/-- **A partition's start**: the first segment, to the pivot. -/
theorem p_ps (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hC : WCut C [] []) (hD : WCut D [] [])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PP0 m0 xs rm L A cur B)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σS0 C D p Sy (Kit.writable F C) = true) (hw : writesWithin Sy limF = true) :
    ∃ t, AtQ rt σ S m0 k D (PPs side m0 xs rm L A cur B t) s := by
  obtain ⟨-, -, -, -, -, hlc, hsl, pp, hpv⟩ := hA.p
  have e3 : g 3 = To m0 0 := (hA.fixed.regs .rdx).trans (at_zero _).symm
  refine ⟨pp, _, leafN hb hS hC.frame (hC.got hA) hD hA hm hpc hok rfl ⟨pp, 0, [], [], ?_,
    sl_leaf hb hS hA hC.frame hm hw hlc.size hsl, elems_nil, elems_nil⟩⟩
  exact { loop := hlc.ghost rfl rfl rfl rfl rfl, piv := hpv.ghost rfl rfl, bytes := shN hlc.len
          adr := hlc.adr
          back := by
            show BinOp.apply .add .W64 (g 3) (BinOp.apply .shl .W64 (g 21) (BitVec.ofNat 64 5)) = _
            rw [shN hlc.len, e3]; exact addR (by omega)
          cnt := toN (by decide), tgt := hpv.idx, le := Nat.zero_le _, ph := .inl rfl, sum := rfl, perm := by simp }

/-- The segment's end reached. -/
theorem ps_jn (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) (hC : WCut C [] [])
    (hD : WCut D [] [])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PPs side m0 xs rm L A cur B t)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 [] C D p Sy (Kit.writable F C) = true) (hw : writesWithin Sy limF = true)
    (hc : (!CmpOp.apply .ult .W64 (g 30)
      (BinOp.apply .add .W64 (g 20) (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 5)))) = true) :
    AtQ rt σ S m0 k D (PJn side m0 xs rm L A cur B t) s := by
  obtain ⟨-, -, -, -, -, pp, i, X, Y, h, hsm⟩ := hA.p
  have hl := h.loop.size
  have ht := h.tn
  have hle := h.le
  rw [h.seg, h.adr, v_ult hb (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain rfl : i = t := by omega
  exact ⟨_, leafN hb hS hC.frame (hC.got hA) hD hA hm hpc hok rfl ⟨pp, X, Y,
    h.ghost (h.loop.ghost rfl rfl rfl rfl rfl) (h.piv.ghost rfl rfl) rfl rfl rfl rfl rfl,
    sm_leaf hb hS hK hA hC.frame hm hw hl (by have := h.sum; omega) hsm⟩⟩

/-- The segment's first entry. -/
theorem ps_pi (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) (hC : WCut C [] [])
    (hD : WCut D [(30, 32), (27, 32)] [(.var 30, 2, 0), (.var 27, 3, 0)])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PPs side m0 xs rm L A cur B t)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σSg C D p Sy (Kit.writable F C) = true) (hw : writesWithin Sy limF = true)
    (hc : (!CmpOp.apply .ult .W64 (g 30)
      (BinOp.apply .add .W64 (g 20) (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 5)))) = false) :
    ∃ i, AtQ rt σ S m0 k D (PPi side m0 xs rm L A cur B t i) s := by
  obtain ⟨-, -, -, -, -, pp, i, X, Y, h, hsm⟩ := hA.p
  have hl := h.loop.size
  have ht := h.tn
  have hle := h.le
  have hpl := h.piv.lt
  have hseg := h.seg
  rw [hseg, h.adr, v_ult hb (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at hc
  have hi : i < t := by omega
  have hne := h.ne hi
  have a0 : gOf σSg (C.envAt k g st.data) 30 = _ := h.adr
  have a1 : gOf σSg (C.envAt k g st.data) 27 = _ := h.piv.adr
  refine ⟨i, _, leafQ hb hS hC.frame (hC.got hA) hD hA hm hpc hok rfl (fun w hw => ?_)
    (List.pairwise_pair.mpr ?_) ⟨al0 (by rw [hD.rs]; rfl) rfl, al0 (by rw [hD.rs]; rfl) rfl, trivial⟩ ⟨hi, pp, X, Y,
      h.ghost (h.loop.ghost rfl rfl rfl rfl rfl) (h.piv.ghost rfl rfl) rfl rfl rfl rfl rfl,
      sm_leaf hb hS hK hA hC.frame hm hw hl (by have := h.sum; omega) hsm, hseg⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by decide, by rw [a0]; exact v_win hb (by omega)⟩
    · exact ⟨by decide, by rw [a1]; exact v_win hb (by omega)⟩
  · rw [a0, a1]; exact vv_apart hb (by omega) (by omega) (by omega)

/-- **The comparison**: the base and the carry, of the entry's side. -/
theorem pi_st (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) {bas : Sym} {c : SBool}
    (hC : WCut C [(30, 32), (27, 32)] alC)
    (hD : WCut D [(30, 32), (37, 32)] [(.var 30, 2, 0), (add64 (.var 35) (.var 36), 3, 0)])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PPi side m0 xs rm L A cur B t i)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 (σSt bas) C D p Sy (Kit.writable F C) = true) (hw : writesWithin Sy limF = true)
    (hcf : Sy.flags.cf = some c)
    (hbas : ∃ b : Bool, c.eval (C.envAt k g st.data) = (b != side) ∧ bas.eval (C.envAt k g st.data) =
      if b = true then g 3 else BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 31)) :
    AtQ rt σ S m0 k D (PSt side m0 xs rm L A cur B t i) s := by
  obtain ⟨-, -, -, -, -, hi, pp, X, Y, h, hsm, e33⟩ := hA.p
  obtain ⟨b, hcb, hbs⟩ := hbas
  have hl := h.loop.size
  have ht := h.tn
  have hsum := h.sum
  have e3 : g 3 = To m0 0 := (hA.fixed.regs .rdx).trans (at_zero _).symm
  have e31 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 31) =
      To m0 (32 * (cur.length - (i + 1))) := by
    rw [h.back]; exact subL (by omega)
  have hsl : 32 * slot b cur.length X Y + 32 ≤ 32 * Kn m0 := by
    cases b <;> simp only [slot, ↓reduceIte, Bool.false_eq_true] <;> omega
  have a0 : gOf (σSt bas) (C.envAt k g st.data) 30 = _ := h.adr
  have a1 : gOf (σSt bas) (C.envAt k g st.data) 37 = To m0 (32 * slot b cur.length X Y) := by
    show BinOp.apply .add .W64 (bas.eval (C.envAt k g st.data))
      (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 5)) = _
    rw [hbs, shN h.cnt]
    cases b
    · rw [ite_eq_right (by decide), e31]; exact addR (by simp only [slot, Bool.false_eq_true, ↓reduceIte]; omega)
    · rw [ite_eq_left rfl, e3]; exact addR (by simp only [slot, ↓reduceIte]; omega)
  refine ⟨_, leafQ hb hS hC.frame (hC.got hA) hD hA hm hpc hok rfl (fun w hw => ?_)
    (List.pairwise_pair.mpr ?_) ⟨al0 (by rw [hD.rs]; rfl) rfl, al0 (j := 37) (by rw [hD.rs]; rfl) rfl, trivial⟩
      ⟨hi, pp, X, Y, b, ?_, sm_leaf hb hS hK hA hC.frame hm hw hl (by omega) hsm, e33,
        (hm.flags.1 c hcf).trans hcb, a1⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by decide, by rw [a0]; exact v_win hb (by omega)⟩
    · exact ⟨by decide, by rw [a1]; exact t_win hb (by decide) hsl⟩
  · rw [a0, a1]; exact vt_disj hb (by decide) (by omega) hsl
  · exact { h with
      loop := h.loop.ghost rfl rfl rfl rfl rfl, piv := h.piv.ghost rfl rfl, back := e31 }

/-- **The store**: the entry in its slot; the scan at the next one. -/
theorem st_facts (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) (h14 : xs.length ≤ 2 ^ 14)
    (hC : WCut C [(30, 32), (37, 32)] alC)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PSt side m0 xs rm L A cur B t i)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hw : writesWithin Sy lim3 = true ∧ EntFrom 3 0 2 Sy = true)
    {g' : Nat → BitVec 64} (e20 : g' 20 = g 20) (e21 : g' 21 = g 21) (e22 : g' 22 = g 22) (e23 : g' 23 = g 23)
    (e24 : g' 24 = g 24) (e27 : g' 27 = g 27) (e28 : g' 28 = g 28) (e29 : g' 29 = g 29)
    (e30 : g' 30 = BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 30)) (e31 : g' 31 = g 31)
    (e32 : ∀ (b : Bool) (n : Nat), st.data.status.cf = (b != side) → (g 32).toNat = n → n < 2 ^ 20 →
      (g' 32).toNat = n + if b = true then 1 else 0) (e34 : g' 34 = g 34) :
    i < t ∧ t ≤ cur.length ∧ g 33 = Vo m0 (32 * (A.length + t)) ∧ g' 30 = Vo m0 (32 * (A.length + (i + 1))) ∧
      ∃ pp X Y, Scan side m0 xs rm L A cur B pp (i + 1) (i + 1) t X Y g' ∧ ScanM m0 s.data.dmem A cur B X Y := by
  obtain ⟨-, -, -, -, -, hi, pp, X, Y, b, h, hsm, e33, hcf, e37⟩ := hA.p
  have hl := h.loop.size
  have ht := h.tn
  have hsum := h.sum
  have hi' : i < cur.length := by omega
  have e30' : g' 30 = Vo m0 (32 * (A.length + (i + 1))) := by
    rw [e30, h.adr]; exact addL (by omega)
  refine ⟨hi, ht, e33, e30', pp, _, _, h.next hi' (t' := t) b (h.loop.ghost e20 e21 e22 e23 e24)
    (h.piv.ghost e27 e28) (by rw [e29]; exact h.tgt) e30' (by rw [e31]; exact h.back)
    (e32 b _ hcf h.cnt (by omega)) e34 (by omega) ?_, put_leaf hb hS hK hA hC hm hw hl hsum hi' h.adr e37 hsm⟩
  rcases h.ph with hp | ⟨h1, h2, h3⟩
  · exact .inl hp
  · exact .inr ⟨h1, by omega, h3.trans (pside_mono b _)⟩

/-- The next entry. -/
theorem st_pi (hb : Base rt S σ xs rm m0) (hS : F ≤ S)
    (hC : WCut C [(30, 32), (37, 32)] alC) (hD : WCut D [(30, 32), (27, 32)] [(.var 30, 2, 0), (.var 27, 3, 0)])
    {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C Q) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σ' C D p Sy (Kit.writable F C) = true) (h18 : sv σ' 18 = .var 18)
    (h33 : gOf σ' (C.envAt k g st.data) 33 = g 33)
    (hf : i < t ∧ t ≤ cur.length ∧ g 33 = Vo m0 (32 * (A.length + t)) ∧
      gOf σ' (C.envAt k g st.data) 30 = Vo m0 (32 * (A.length + (i + 1))) ∧
      ∃ pp X Y, Scan side m0 xs rm L A cur B pp (i + 1) (i + 1) t X Y (gOf σ' (C.envAt k g st.data)) ∧
        ScanM m0 s.data.dmem A cur B X Y)
    (hc : CmpOp.apply .ult .W64 (gOf σ' (C.envAt k g st.data) 30) (g 33) = true) :
    AtQ rt σ S m0 k D (PPi side m0 xs rm L A cur B t (i + 1)) s := by
  obtain ⟨hi, ht, e33, e30, pp, X, Y, h, hsm⟩ := hf
  have hl := h.loop.size
  have hpl := h.piv.lt
  have a1 := h.piv.adr
  rw [e30, e33, v_ult hb (by omega) (by omega), decide_eq_true_eq] at hc
  have hi1 : i + 1 < t := by omega
  have hne := h.ne hi1
  refine ⟨_, leafQ hb hS hC.frame (hC.got hA) hD hA hm hpc hok h18 (fun w hw => ?_)
    (List.pairwise_pair.mpr ?_) ⟨al0 (by rw [hD.rs]; rfl) rfl, al0 (by rw [hD.rs]; rfl) rfl, trivial⟩
    ⟨hi1, pp, X, Y, h, hsm, h33.trans e33⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by decide, by rw [e30]; exact v_win hb (by omega)⟩
    · exact ⟨by decide, by rw [a1]; exact v_win hb (by omega)⟩
  · rw [e30, a1]; exact vv_apart hb (by omega) (by omega) (by omega)

/-- The segment's last entry. -/
theorem st_jn (hb : Base rt S σ xs rm m0) (hS : F ≤ S)
    (hC : WCut C [(30, 32), (37, 32)] alC) (hD : WCut D [] [])
    {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C Q) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σ' C D p Sy (Kit.writable F C) = true) (h18 : sv σ' 18 = .var 18)
    (hf : i < t ∧ t ≤ cur.length ∧ g 33 = Vo m0 (32 * (A.length + t)) ∧
      gOf σ' (C.envAt k g st.data) 30 = Vo m0 (32 * (A.length + (i + 1))) ∧
      ∃ pp X Y, Scan side m0 xs rm L A cur B pp (i + 1) (i + 1) t X Y (gOf σ' (C.envAt k g st.data)) ∧
        ScanM m0 s.data.dmem A cur B X Y)
    (hc : CmpOp.apply .ult .W64 (gOf σ' (C.envAt k g st.data) 30) (g 33) = false) :
    AtQ rt σ S m0 k D (PJn side m0 xs rm L A cur B t) s := by
  obtain ⟨hi, ht, e33, e30, pp, X, Y, h, hsm⟩ := hf
  have hl := h.loop.size
  rw [e30, e33, v_ult hb (by omega) (by omega), decide_eq_false_iff_not] at hc
  obtain rfl : t = i + 1 := by omega
  exact ⟨_, leafN hb hS hC.frame (hC.got hA) hD hA hm hpc hok h18 ⟨pp, X, Y, h, hsm⟩⟩

/-- **The pivot's turn**, at the end of the first segment. -/
theorem jn_pv (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) (hC : WCut C [] [])
    (hD : WCut D [(30, 32), (37, 32)] al)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PJn side m0 xs rm L A cur B t)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σ' C D p Sy (Kit.writable F C) = true) (h18 : sv σ' 18 = .var 18)
    (hw : writesWithin Sy limF = true)
    (hg : AllOf (fun j => gOf σ' (C.envAt k g st.data) j = g j) scanJ)
    (h37 : ∀ x y, g 3 = To m0 0 → g 31 = To m0 (32 * (cur.length - (x + y))) → (g 32).toNat = x →
      x + y < cur.length →
        gOf σ' (C.envAt k g st.data) 37 = To m0 (32 * if side = true then x else cur.length - 1 - y))
    (hal : AllOf (fun q => q.1.eval (D.envAt k (gOf σ' (C.envAt k g st.data)) s.data) =
      (D.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2) al)
    (hc : CmpOp.apply .eq .W64 (g 29) (g 21) = false) :
    AtQ rt σ S m0 k D (PPv side m0 xs rm L A cur B) s := by
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hsm⟩ := hA.p
  have hl := h.loop.size
  have hpl := h.piv.lt
  have hsum := h.sum
  rw [eqN h.tgt h.loop.len, decide_eq_false_iff_not] at hc
  obtain rfl : t = pp := h.ph.elim id fun h => absurd h.1 hc
  have kp : ∀ j ∈ scanJ, gOf σ' (C.envAt k g st.data) j = g j := fun j hj => mem_of_allOf hg hj
  have e3 : g 3 = To m0 0 := (hA.fixed.regs .rdx).trans (at_zero _).symm
  have a1 : gOf σ' (C.envAt k g st.data) 37 = To m0 (32 * slot side cur.length X Y) :=
    h37 X.length Y.length e3 (by rw [h.back, hsum]) h.cnt (by omega)
  have a0 : gOf σ' (C.envAt k g st.data) 30 = _ := (kp 30 (by decide)).trans h.adr
  have hsl : 32 * slot side cur.length X Y + 32 ≤ 32 * Kn m0 := by
    cases side <;> simp only [slot, ↓reduceIte, Bool.false_eq_true] <;> omega
  refine ⟨_, leafQ hb hS hC.frame (hC.got hA) hD hA hm hpc hok h18 (fun w hw => ?_)
    (List.pairwise_pair.mpr ?_) hal ⟨t, X, Y,
      h.ghost (h.loop.ghost (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide))
        (kp _ (by decide))) (h.piv.ghost (kp _ (by decide)) (kp _ (by decide))) (kp _ (by decide)) (kp _ (by decide))
        (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide)),
      sm_leaf hb hS hK hA hC.frame hm hw hl (by omega) hsm, a1⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by decide, by rw [a0]; exact v_win hb (by omega)⟩
    · exact ⟨by decide, by rw [a1]; exact t_win hb (by decide) hsl⟩
  · rw [a0, a1]; exact vt_disj hb (by decide) (by omega) hsl

/-- **The pivot stored**, on its side: the last segment, to `n`. -/
theorem pv_ps (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) (h14 : xs.length ≤ 2 ^ 14)
    (hC : WCut C [(30, 32), (37, 32)] alC) (hD : WCut D [] [])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PPv side m0 xs rm L A cur B)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σ' C D p Sy (Kit.writable F C) = true) (h18 : sv σ' 18 = .var 18)
    (hw : writesWithin Sy lim3 = true ∧ EntFrom 3 0 2 Sy = true)
    (hg : AllOf (fun j => gOf σ' (C.envAt k g st.data) j = g j) keepJ)
    (e29 : gOf σ' (C.envAt k g st.data) 29 = g 21)
    (e30 : gOf σ' (C.envAt k g st.data) 30 = BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 30))
    (e31 : gOf σ' (C.envAt k g st.data) 31 =
      BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 31))
    (e32 : ∀ n, (g 32).toNat = n → n < 2 ^ 20 →
      (gOf σ' (C.envAt k g st.data) 32).toNat = n + if side = true then 1 else 0) :
    AtQ rt σ S m0 k D (PPs side m0 xs rm L A cur B cur.length) s := by
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hsm, e37⟩ := hA.p
  have hl := h.loop.size
  have hi := h.piv.lt
  have hsum := h.sum
  have kp : ∀ j ∈ keepJ, gOf σ' (C.envAt k g st.data) j = g j := fun j hj => mem_of_allOf hg hj
  refine ⟨_, leafN hb hS hC.frame (hC.got hA) hD hA hm hpc hok h18 ⟨pp, pp + 1, _, _,
    h.next hi side (h.loop.ghost (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide))
      (kp _ (by decide)))
      (h.piv.ghost (kp _ (by decide)) (kp _ (by decide))) (by rw [e29]; exact h.loop.len)
      (by rw [e30, h.adr]; exact addL (by omega)) (by rw [e31, h.back]; exact subL (by omega))
      (e32 _ h.cnt (by omega)) (kp _ (by decide)) hi (.inr ⟨rfl, by omega, pside_own _⟩),
    put_leaf hb hS hK hA hC hm hw hl hsum hi h.adr e37 hsm⟩⟩

/-- **The scan at `n`**: `memcpy` copies the left part to `cur`'s start. -/
theorem jn_cl (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    (hcpy : MemcpySpec rt (S - F)) (hC : WCut C [] []) (hD : WCut D [] [])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PJn side m0 xs rm L A cur B t)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) {j : Nat}
    (hpc : Stop.Ok (C.envAt k g st.data) k s (.call "memcpy" j)) (hj : D.i = j)
    (hok : callOk2 σCl [] [] C D p Sy (Kit.writable F C) [] [] = true) (hw : writesWithin Sy limF = true)
    (hcall : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.var 20) ∧ Sy.reg .rsi = some (.var 3) ∧
      Sy.reg .rdx = some (shl5 (.var 32)))
    (hc : CmpOp.apply .eq .W64 (g 29) (g 21) = true) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k D (PCl side m0 xs rm L A cur B)) s := by
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hsm⟩ := hA.p
  obtain ⟨c0, c1, c2, c3⟩ := hcall
  have hl := h.loop.size
  have hpl := h.piv.lt
  have hsum := h.sum
  have e3 : g 3 = To m0 0 := (hA.fixed.regs .rdx).trans (at_zero _).symm
  rw [eqN h.tgt h.loop.len, decide_eq_true_eq] at hc
  subst hc
  have hpos : 1 ≤ (pside side X Y).length := h.ph.elim (fun h => by omega) fun h => h.2.2
  obtain ⟨hsl, hX, hY⟩ := sm_leaf hb hS hK hA hC.frame hm hw hl hsum.le hsm
  have hs : X = [] ∨ InVS m0 xs (To m0 0, 32 * X.length) := by
    rcases X with - | ⟨z, X⟩
    · exact .inl rfl
    · exact .inr (t_win hb (by simp) (by omega))
  have hst : Apart (Vo m0 (32 * A.length)) (32 * X.length) (To m0 0) (32 * X.length) := by
    by_cases h0 : X.length = 0
    · unfold Apart; omega
    · exact vt_disj hb (by omega) (by omega) (by omega)
  have e17 := Kit.base17 hA
  have e18 := hC.got hA
  obtain ⟨hreg, hba⟩ := win_regs hb hD.rs hD.ro hD.born (g := gOf σCl (C.envAt k g st.data))
    e17 e18 (fun w hw => by cases hw) List.Pairwise.nil
  refine Eventually.mono (Kit.memcpy_at (Stp := fun _ => False) hb hS (by decide) hcpy hA hC.frame hD.frame
    (by rw [hD.dirty]; exact List.mem_singleton_self _) hD.bounds hm c0 hpc hj hok
    (fun r b n hr hbn => by rw [hC.born] at hbn; cases hbn) (fun a ⟨q, hq, _⟩ => by cases hq) hs
    (v_win hb (by omega)) hst ((hm.regs .rdi _ c1).trans h.loop.adr) ((hm.regs .rsi _ c2).trans e3)
    ((hm.regs .rdx _ c3).trans (shN h.cnt)) hX hreg hba
    (fun _ _ q hq => by rw [hD.aliases] at hq; cases hq) ?_) fun _ h => h.elim id False.elim
  intro d2 hcp hkp _ _
  have kV : ∀ o < 32 * xs.length, (o < 32 * A.length ∨ 32 * (A.length + X.length) ≤ o) →
      d2.dmem.get? (Vo m0 o) = s.data.dmem.get? (Vo m0 o) := fun o ho hout =>
    hkp _ (v_vs hb ho) fun h => by have := v_in hb (by omega) ho h; omega
  have kT : ∀ o < 32 * cur.length, d2.dmem.get? (To m0 o) = s.data.dmem.get? (To m0 o) := fun o ho =>
    hkp _ (t_vs hb (by omega)) (t_not_v hb (by omega) (by omega))
  refine ⟨pp, X, Y, { loop := h.loop.ghost rfl rfl rfl rfl rfl, piv := h.piv.ghost rfl rfl, bytes := h.bytes
                      cnt := h.cnt, cntB := shN h.cnt, sum := hsum
                      perm := by simpa using h.perm, pos := hpos },
    { pre := elems_keep hsl.1 fun j _ h2 => kV j (by omega) (.inl (by omega)), lft := hcp
      mid := by rw [List.take_zero]; exact elems_nil
      suf := elems_keep hsl.2.2 fun j h1 h2 => kV j (by omega) (.inr (by omega))
      scr := elems_keep hY fun j _ h2 => kT j (by omega) }⟩

/-! ## The run -/

/-- The scan ends: an entry a turn. -/
theorem scan_run {Pi Ss : Nat → MachineState → Prop} {J : MachineState → Prop} {t : Nat}
    (hlt : ∀ i st, Pi i st → i < t) (hpi : ∀ i st, Pi i st → Eventually (step1 Host.exe) (Ss i) st)
    (hs : ∀ i st, Ss i st → Eventually (step1 Host.exe) (fun s => Pi (i + 1) s ∨ J s) st) :
    ∀ n i st, t - i ≤ n → Pi i st → Eventually (step1 Host.exe) J st
  | 0, i, st, hn, h => absurd (hlt i st h) (by omega)
  | n + 1, i, st, hn, h => Eventually.bind (hpi i st h) fun _ h1 => Eventually.bind (hs i _ h1) fun _ h2 =>
      h2.elim (scan_run hlt hpi hs n (i + 1) _ (by omega)) fun h3 => .done _ h3

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
