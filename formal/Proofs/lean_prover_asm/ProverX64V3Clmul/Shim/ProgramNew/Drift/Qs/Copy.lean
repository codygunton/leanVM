module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.ScanRun

/-!
# `quicksort`: the right part copied back

After `memcpy` of the left part (`cl`), the right part goes back reversed: two entries a turn (`rc`), the
odd one last (`ro`), to `rd`. The lemmas are over the cuts of either partition (`side`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable (side : Bool) (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat)
  (A cur B : List Ent)

/-- The right count (45), the right part's start (48, in the equal partition only). -/
structure Rgt (pp : Nat) (X Y : List Ent) (g : Nat → BitVec 64) : Prop where
  two : Two side m0 xs rm L A cur B pp X Y g
  cnt : (g 45).toNat = Y.length
  start : side = true → g 48 = Vo m0 (32 * (A.length + X.length))

/-- **The copies' ghosts** after `x` entries: the scratch's end (44), `x` (40), the next source (`s`) and
its slot (47). -/
structure Cpy (pp x : Nat) (X Y : List Ent) (g : Nat → BitVec 64) : Prop where
  rgt : Rgt side m0 xs rm L A cur B pp X Y g
  lt : x < Y.length
  end_ : g 44 = To m0 (32 * cur.length)
  idx : (g 40).toNat = x
  slt : g 47 = Vo m0 (32 * (A.length + X.length + x))

/-- At the turn of entries `x` and `x + 1`. -/
def PRc (x : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp X Y, Cpy side m0 xs rm L A cur B pp x X Y g ∧ Back m0 d.dmem cur.length A X Y B x ∧ x % 2 = 0 ∧
    x + 2 ≤ Y.length ∧ (g 41).toNat = Y.length - Y.length % 2 ∧
    g 42 = Vo m0 (32 * (A.length + X.length + x) + 32) ∧ g 43 = To m0 (32 * (cur.length - 1 - x)) ∧
      g 46 = To m0 (32 * (cur.length - 2 - x))

/-- At the odd entry, the last one. -/
def PRo (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp x X Y, Cpy side m0 xs rm L A cur B pp x X Y g ∧ Back m0 d.dmem cur.length A X Y B x ∧
    x + 1 = Y.length ∧ g 46 = To m0 (32 * (cur.length - 1 - x))

/-- `cur` partitioned. -/
def PRd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pp X Y, Rgt side m0 xs rm L A cur B pp X Y g ∧ Back m0 d.dmem cur.length A X Y B Y.length

end

/-- The ghosts of `Two`. -/
def twoJ : List Nat := [20, 21, 22, 23, 24, 27, 28, 32, 34, 38]

section
variable {side : Bool} {m0 : MachineData} {xs : List Ent} {rm : List (BitVec 64 × Nat)} {L : Nat}
  {A cur B : List Ent} {pp : Nat} {X Y : List Ent} {g g' : Nat → BitVec 64}

theorem Two.keep (h : Two side m0 xs rm L A cur B pp X Y g) (hg : AllOf (fun j => g' j = g j) twoJ) :
    Two side m0 xs rm L A cur B pp X Y g' := by
  have kp : ∀ j ∈ twoJ, g' j = g j := fun j hj => mem_of_allOf hg hj
  exact h.ghost (h.loop.ghost (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide)) (kp _ (by decide))
    (kp _ (by decide))) (h.piv.ghost (kp _ (by decide)) (kp _ (by decide))) (kp _ (by decide)) (kp _ (by decide))
    (kp _ (by decide))

theorem Rgt.keep (h : Rgt side m0 xs rm L A cur B pp X Y g) (hg : AllOf (fun j => g' j = g j) twoJ)
    (e45 : g' 45 = g 45) (e48 : g' 48 = g 48) : Rgt side m0 xs rm L A cur B pp X Y g' :=
  ⟨h.two.keep hg, by rw [e45]; exact h.cnt, fun hs => by rw [e48]; exact h.start hs⟩

/-- The right part's length, as the code computes it. -/
theorem Two.right (h : Two side m0 xs rm L A cur B pp X Y g) :
    (BinOp.apply .sub .W64 (g 21) (g 32)).toNat = Y.length := by
  have := h.sum
  rw [cnt_sub h.loop.len h.cnt (by omega)]
  omega

end

/-! ## The leaves -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {g : Nat → BitVec 64} {st s : MachineState}
  {side : Bool} {C D : Cut2} {ws : List (Nat × Nat)} {al alC : List (Sym × Nat × Int)} {Sy : SState}
  {σ' : List (Nat × Sym)} {p x : Nat} {Q : (Nat → BitVec 64) → MachineData → Prop}

/-- A partitioned slice across a leaf that writes only the frame. -/
theorem back_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C P g st)
    (hcA : Kit.FrameCut F C) (hm : Match (C.envAt k g st.data) Sy s.data) (hw : writesWithin Sy limF = true)
    (hl : A.length + cur.length + B.length = xs.length) {X Y : List Ent} (hs : X.length + Y.length = cur.length)
    (hx : x ≤ Y.length) (h : Back m0 st.data.dmem cur.length A X Y B x) :
    Back m0 s.data.dmem cur.length A X Y B x := by
  have := h.put hs (zs := []) (d' := s.data.dmem) hx (by simp)
    (fun o ho _ => vs_frame hb hS hA hcA hm hw (v_vs hb (by omega)))
    (fun o ho => vs_frame hb hS hA hcA hm hw (t_vs hb (by omega))) elems_nil
  exact this

omit [Host] in
/-- `ro`'s and `rc`'s source, from the scratch's end. -/
theorem src_al {i : Nat} (e44 : g 44 = To m0 (32 * cur.length)) (hi : i ≤ cur.length) :
    BinOp.apply .add .W64 (g 44) (-BitVec.ofNat 64 (32 * i)) = To m0 (32 * (cur.length - i)) := by
  rw [ad, e44]
  exact back (by omega)

/-- **Into the turn of two entries.** -/
theorem to_rc (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0) (h14 : xs.length ≤ 2 ^ 14)
    (hcA : Kit.FrameCut F C) (e18 : g 18 = gotAddr "memcpy")
    (hD : WCut D [(43, 32), (46, 32), (47, 64)]
      [(.var 43, 2, 0), (add64 (.var 44) (shl5 (.bin .xor .W64 (.var 40) cL)), 3, 0), (.var 42, 4, 32)])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C Q) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σ' C D p Sy (Kit.writable F C) = true) (h18 : sv σ' 18 = .var 18)
    (hQ : PRc side m0 xs rm L A cur B x (gOf σ' (C.envAt k g st.data)) s.data) :
    AtQ rt σ S m0 k D (PRc side m0 xs rm L A cur B x) s := by
  obtain ⟨pp, X, Y, h, -, h2, hx, -, e42, e43, e46⟩ := id hQ
  have hl := h.rgt.two.loop.size
  have hsum := h.rgt.two.sum
  have e47 := h.slt
  refine ⟨_, leafQ hb hS hcA e18 hD hA hm hpc hok h18 (fun w hw => ?_) ?_
    ⟨al0 (by rw [hD.rs]; rfl) rfl, al0 (j := 46) (by rw [hD.rs]; rfl) ?_, ?_, trivial⟩ hQ⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨by decide, by rw [e43]; exact t_win hb (by decide) (by omega)⟩
    · exact ⟨by decide, by rw [e46]; exact t_win hb (by decide) (by omega)⟩
    · exact ⟨by decide, by rw [e47]; exact v_win hb (by omega)⟩
  · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · show Apart (gOf σ' _ 43) 32 (gOf σ' _ 46) 32
        rw [e43, e46]; exact tt_apart hb (by omega) (by decide) (by decide) (by omega) (by omega)
      · show Apart (gOf σ' _ 43) 32 (gOf σ' _ 47) 64
        rw [e43, e47]; exact apart_symm (vt_disj hb (by decide) (by omega) (by omega))
    · show Apart (gOf σ' _ 46) 32 (gOf σ' _ 47) 64
      rw [e46, e47]; exact apart_symm (vt_disj hb (by decide) (by omega) (by omega))
  · show BinOp.apply .add .W64 (gOf σ' _ 44) (BinOp.apply .shl .W64 (BinOp.apply .xor .W64 (gOf σ' _ 40)
      (BitVec.ofNat 64 576460752303423486)) (BitVec.ofNat 64 5)) = gOf σ' _ 46
    rw [shXor h.idx h2 (by omega), src_al h.end_ (by omega), e46]
    exact congrArg (fun i => To m0 (32 * i)) (by omega)
  · show gOf σ' (C.envAt k g st.data) 42 =
      (D.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 4 + BitVec.ofInt 64 32
    rw [Kit.base_of (B := D) (r := 4) (j := 47) (n := 64) (by rw [hD.rs]; rfl)]
    show gOf σ' (C.envAt k g st.data) 42 = gOf σ' (C.envAt k g st.data) 47 + BitVec.ofNat 64 32
    rw [e42, e47, addr_add]

/-- **Into the odd entry.** -/
theorem to_ro (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    (hcA : Kit.FrameCut F C) (e18 : g 18 = gotAddr "memcpy") {rs : Sym}
    (hD : WCut D [(46, 32), (47, 32)] [(add64 (.var 44) (shl5 (.un .not .W64 (.var 40))), 2, 0),
      (add64 rs (shl5 (.var 40)), 3, 0)])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C Q) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + D.i))
    (hok : edgeOkF 18 σ' C D p Sy (Kit.writable F C) = true) (h18 : sv σ' 18 = .var 18)
    (hrs : ∀ pp X Y, Rgt side m0 xs rm L A cur B pp X Y (gOf σ' (C.envAt k g st.data)) →
      rs.eval (D.envAt k (gOf σ' (C.envAt k g st.data)) s.data) = Vo m0 (32 * (A.length + X.length)))
    (hQ : PRo side m0 xs rm L A cur B (gOf σ' (C.envAt k g st.data)) s.data) :
    AtQ rt σ S m0 k D (PRo side m0 xs rm L A cur B) s := by
  obtain ⟨pp, x, X, Y, h, -, hx, e46⟩ := id hQ
  have hl := h.rgt.two.loop.size
  have hsum := h.rgt.two.sum
  have e47 := h.slt
  refine ⟨_, leafQ hb hS hcA e18 hD hA hm hpc hok h18 (fun w hw => ?_) (List.pairwise_pair.mpr ?_)
    ⟨al0 (j := 46) (by rw [hD.rs]; rfl) ?_, al0 (j := 47) (by rw [hD.rs]; rfl) ?_, trivial⟩ hQ⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by decide, by rw [e46]; exact t_win hb (by decide) (by omega)⟩
    · exact ⟨by decide, by rw [e47]; exact v_win hb (by omega)⟩
  · show Apart (gOf σ' _ 46) 32 (gOf σ' _ 47) 32
    rw [e46, e47]; exact apart_symm (vt_disj hb (by decide) (by omega) (by omega))
  · show BinOp.apply .add .W64 (gOf σ' _ 44) (BinOp.apply .shl .W64 (UnOp.apply .not .W64 (gOf σ' _ 40))
      (BitVec.ofNat 64 5)) = gOf σ' _ 46
    rw [shNot h.idx, src_al h.end_ (by omega), e46]
    exact congrArg (fun i => To m0 (32 * i)) (by omega)
  · show BinOp.apply .add .W64 (rs.eval _) (BinOp.apply .shl .W64 (gOf σ' _ 40) (BitVec.ofNat 64 5)) = gOf σ' _ 47
    rw [hrs pp X Y h.rgt, shN h.idx, e47]
    exact addR (by omega)

/-- **The copies' starts**, from after the `memcpy`: the right count, the scratch's end. -/
theorem cl_vals (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C Q) g st) {pp : Nat}
    {X Y : List Ent} (h : Two side m0 xs rm L A cur B pp X Y g) :
    BinOp.apply .add .W64 (g 3) (g 34) = To m0 (32 * cur.length) ∧
      BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 3) (BitVec.ofNat 64 18446744073709551584)) (g 34) =
        To m0 (32 * (cur.length - 1)) := by
  have hbig := h.loop.big
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  rw [e3, h.bytes]
  exact ⟨add0, last_ev (by omega)⟩

omit [Host] in
/-- The first turn, above one entry. -/
theorem cl_rc {pp : Nat} {X Y : List Ent} {g' : Nat → BitVec 64} {d : MachineData}
    (h : Two side m0 xs rm L A cur B pp X Y g) (hbk : Back m0 d.dmem cur.length A X Y B 0) (h2 : 2 ≤ Y.length)
    (h14 : cur.length ≤ 2 ^ 14) (hg : AllOf (fun j => g' j = g j) twoJ)
    (e44 : g' 44 = To m0 (32 * cur.length)) (e45 : g' 45 = BinOp.apply .sub .W64 (g 21) (g 32))
    (e40 : g' 40 = BitVec.ofNat 64 0)
    (e41 : g' 41 = BinOp.apply .and .W64 (BinOp.apply .sub .W64 (g 21) (g 32)) (BitVec.ofNat 64 18446744073709551614))
    (e42 : g' 42 = Vo m0 (32 * (A.length + X.length) + 32)) (e43 : g' 43 = To m0 (32 * (cur.length - 1)))
    (e46 : g' 46 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (To m0 (32 * (cur.length - 1))))
    (e47 : g' 47 = Vo m0 (32 * (A.length + X.length)))
    (e48 : side = true → g' 48 = Vo m0 (32 * (A.length + X.length))) :
    PRc side m0 xs rm L A cur B 0 g' d := by
  have hsum := h.sum
  exact ⟨pp, X, Y, ⟨⟨h.keep hg, by rw [e45]; exact h.right, e48⟩, by omega, e44, by rw [e40]; rfl, e47⟩, hbk, rfl, h2,
    by rw [e41, andE h.right (by omega), toN (by omega)], e42, e43, by rw [e46]; exact subL (by omega)⟩

omit [Host] in
/-- The one entry. -/
theorem cl_ro {pp : Nat} {X Y : List Ent} {g' : Nat → BitVec 64} {d : MachineData}
    (h : Two side m0 xs rm L A cur B pp X Y g) (hbk : Back m0 d.dmem cur.length A X Y B 0) (h1 : Y.length = 1)
    (hg : AllOf (fun j => g' j = g j) twoJ)
    (e44 : g' 44 = To m0 (32 * cur.length)) (e45 : g' 45 = BinOp.apply .sub .W64 (g 21) (g 32))
    (e40 : g' 40 = BitVec.ofNat 64 0) (e46 : g' 46 = To m0 (32 * (cur.length - 1)))
    (e47 : g' 47 = Vo m0 (32 * (A.length + X.length)))
    (e48 : side = true → g' 48 = Vo m0 (32 * (A.length + X.length))) :
    PRo side m0 xs rm L A cur B g' d :=
  ⟨pp, 0, X, Y, ⟨⟨h.keep hg, by rw [e45]; exact h.right, e48⟩, by omega, e44, by rw [e40]; rfl, e47⟩, hbk, h1.symm, e46⟩

/-- **Two entries copied**: what the turn leaves. -/
theorem rc_facts (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    (hC : WCut C [(43, 32), (46, 32), (47, 64)] alC)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PRc side m0 xs rm L A cur B x)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data)
    (hw : writesWithin Sy lim4 = true ∧ EntFrom 4 0 2 Sy = true ∧ EntFrom 4 32 3 Sy = true) :
    ∃ pp X Y, Cpy side m0 xs rm L A cur B pp x X Y g ∧ Back m0 s.data.dmem cur.length A X Y B (x + 2) ∧
      x % 2 = 0 ∧ x + 2 ≤ Y.length ∧ (g 41).toNat = Y.length - Y.length % 2 ∧
      g 42 = Vo m0 (32 * (A.length + X.length + x) + 32) ∧ g 43 = To m0 (32 * (cur.length - 1 - x)) ∧
      g 46 = To m0 (32 * (cur.length - 2 - x)) := by
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hbk, h2, hx, e41, e42, e43, e46⟩ := hA.p
  have hl := h.rgt.two.loop.size
  have hsum := h.rgt.two.sum
  have hr0 : x < Y.reverse.length := by rw [List.length_reverse]; omega
  have hr1 : x + 1 < Y.reverse.length := by rw [List.length_reverse]; omega
  have kept : ∀ {a}, Kit.VS m0 a → ¬InRange (Vo m0 (32 * (A.length + X.length + x))) 64 a →
      s.data.dmem.get? a = st.data.dmem.get? a := fun ha hout =>
    vs_kept1 hb hS hA hC.frame (r := 4) (j := 47) (n := 64) (by rw [hC.rs]; rfl) hm hw.1 ha
      (by rw [h.slt]; exact hout)
  have z0 : EntAt s.data.dmem (Vo m0 (32 * (A.length + X.length + x))) Y.reverse[x] := by
    have he : EntAt st.data.dmem (g 43) Y.reverse[x] := by
      rw [e43]; exact hbk.src (by omega) (by omega)
    have := ent_leaf hm (r := 4) (r' := 2) (q := 0) (n := 64) (hC.reg (r := 2) rfl) (by decide)
      (hC.reg (r := 0) rfl) hw.2.1 he
    rwa [at_zero, h.slt] at this
  have z1 : EntAt s.data.dmem (Vo m0 (32 * (A.length + X.length + x) + 32)) Y.reverse[x + 1] := by
    have he : EntAt st.data.dmem (g 46) Y.reverse[x + 1] := by
      rw [e46, show cur.length - 2 - x = cur.length - 1 - (x + 1) by omega]; exact hbk.src (by omega) (by omega)
    have := ent_leaf hm (r := 4) (r' := 3) (q := 32) (n := 64) (hC.reg (r := 2) rfl) (by decide)
      (hC.reg (r := 1) rfl) hw.2.2 he
    rwa [h.slt, addr_add] at this
  refine ⟨pp, X, Y, h, ?_, h2, hx, e41, e42, e43, e46⟩
  refine hbk.put hsum (zs := [Y.reverse[x], Y.reverse[x + 1]]) hx ?_ (fun o ho hout => ?_) (fun o ho => ?_)
    (elems_app (elems_one z0) (elems_one z1) rfl)
  · show Y.reverse.take (x + 1 + 1) = _
    rw [List.take_succ_eq_append_getElem hr1, List.take_succ_eq_append_getElem hr0, List.append_assoc]
    rfl
  · refine kept (v_vs hb (by omega)) fun h => ?_
    have := v_in hb (by omega) (by omega) h
    simp only [List.length_cons, List.length_nil] at hout
    omega
  · exact kept (t_vs hb (by omega)) (t_not_v hb (by omega) (by omega))

/-- **The odd entry copied.** -/
theorem ro_facts (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : xs.length ≤ Kn m0)
    (hC : WCut C [(46, 32), (47, 32)] alC)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) C (Kit.Pq F rt σ S m0 C (PRo side m0 xs rm L A cur B)) g st)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hw : writesWithin Sy lim3 = true ∧ EntFrom 3 0 2 Sy = true) :
    PRd side m0 xs rm L A cur B g s.data := by
  obtain ⟨-, -, -, -, -, pp, x, X, Y, h, hbk, hx, e46⟩ := hA.p
  have hl := h.rgt.two.loop.size
  have hsum := h.rgt.two.sum
  have hr0 : x < Y.reverse.length := by rw [List.length_reverse]; omega
  have kept : ∀ {a}, Kit.VS m0 a → ¬InRange (Vo m0 (32 * (A.length + X.length + x))) 32 a →
      s.data.dmem.get? a = st.data.dmem.get? a := fun ha hout =>
    vs_kept1 hb hS hA hC.frame (r := 3) (j := 47) (n := 32) (by rw [hC.rs]; rfl) hm hw.1 ha
      (by rw [h.slt]; exact hout)
  have z0 : EntAt s.data.dmem (Vo m0 (32 * (A.length + X.length + x))) Y.reverse[x] := by
    have he : EntAt st.data.dmem (g 46) Y.reverse[x] := by
      rw [e46]; exact hbk.src (by omega) (by omega)
    have := ent_leaf hm (r := 3) (r' := 2) (q := 0) (n := 32) (hC.reg (r := 1) rfl) (by decide)
      (hC.reg (r := 0) rfl) hw.2 he
    rwa [at_zero, h.slt] at this
  refine ⟨pp, X, Y, h.rgt, ?_⟩
  rw [← hx]
  refine hbk.put hsum (zs := [Y.reverse[x]]) hx.le (List.take_succ_eq_append_getElem hr0) (fun o ho hout => ?_)
    (fun o ho => ?_) (elems_one z0)
  · refine kept (v_vs hb (by omega)) fun h => ?_
    have := v_in hb (by omega) (by omega) h
    simp only [List.length_cons, List.length_nil] at hout
    omega
  · exact kept (t_vs hb (by omega)) (t_not_v hb (by omega) (by omega))

/-- **The next turn**: `x + 2`. -/
theorem rc_next {pp : Nat} {X Y : List Ent} (h : Cpy side m0 xs rm L A cur B pp x X Y g)
    {d : MachineData} (hbk : Back m0 d.dmem cur.length A X Y B (x + 2)) (h2 : x % 2 = 0) (hx : x + 2 ≤ Y.length)
    (h14 : cur.length ≤ 2 ^ 14)
    (e41 : (g 41).toNat = Y.length - Y.length % 2)
    (e42 : g 42 = Vo m0 (32 * (A.length + X.length + x) + 32)) (e43 : g 43 = To m0 (32 * (cur.length - 1 - x)))
    (e46 : g 46 = To m0 (32 * (cur.length - 2 - x)))
    (hc : (!CmpOp.apply .eq .W64 (g 41) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40))) = true) :
    PRc side m0 xs rm L A cur B (x + 2) (gOf σRcN (C.envAt k g st.data)) d := by
  have hsum := h.rgt.two.sum
  have h2x : (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40)).toNat = x + 2 := by
    rw [ad, ofN h.idx, ← BitVec.ofNat_add, toN (by omega)]; omega
  rw [eqN e41 h2x, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  refine ⟨pp, X, Y, ⟨h.rgt.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl, by omega, h.end_,
    h2x, ?_⟩, hbk, by omega, by omega, e41, ?_, ?_, ?_⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 47) = _
    rw [h.slt]; exact addL (by omega)
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 42) = _
    rw [e42]; exact addL (by omega)
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (g 43) = _
    rw [e43]; exact subL2 (by omega)
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (g 46) = _
    rw [e46]; exact subL2 (by omega)

omit [Host] in
/-- The turns done: the right part copied, or its last entry left. -/
theorem rc_end {pp : Nat} {X Y : List Ent} (h : Cpy side m0 xs rm L A cur B pp x X Y g)
    (h14 : cur.length ≤ 2 ^ 14) (e41 : (g 41).toNat = Y.length - Y.length % 2)
    (hc : (!CmpOp.apply .eq .W64 (g 41) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40))) = false) {b : Bool}
    (hc2 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 45) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b) :
    x + 2 = Y.length - Y.length % 2 ∧ b = decide (Y.length % 2 = 0) := by
  have hsum := h.rgt.two.sum
  have hlt := h.lt
  have h2x : (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40)).toNat = x + 2 := by
    rw [ad, ofN h.idx, ← BitVec.ofNat_add, toN (by omega)]; omega
  rw [eqN e41 h2x, Bool.not_eq_false', decide_eq_true_eq] at hc
  exact ⟨hc.symm, by rw [← hc2, bit0 h.rgt.cnt]⟩

/-- The last entry left. -/
theorem rc_odd {pp : Nat} {X Y : List Ent} (h : Cpy side m0 xs rm L A cur B pp x X Y g)
    {d : MachineData} (hbk : Back m0 d.dmem cur.length A X Y B (x + 2)) (hx : x + 3 = Y.length)
    (h14 : cur.length ≤ 2 ^ 14) (e43 : g 43 = To m0 (32 * (cur.length - 1 - x))) :
    PRo side m0 xs rm L A cur B (gOf σRcO (C.envAt k g st.data)) d := by
  have hsum := h.rgt.two.sum
  refine ⟨pp, x + 2, X, Y, ⟨h.rgt.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl, by omega,
    h.end_, ?_, ?_⟩, hbk, hx, ?_⟩
  · show (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40)).toNat = _
    rw [ad, ofN h.idx, ← BitVec.ofNat_add, toN (by omega)]; omega
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 47) = _
    rw [h.slt]; exact addL (by omega)
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (g 43) = _
    rw [e43]; exact subL2 (by omega)

/-- The turns end: two entries a turn. -/
theorem copy_run {Rc : Nat → MachineState → Prop} {J : MachineState → Prop} {n : Nat}
    (hlt : ∀ x st, Rc x st → x < n)
    (hs : ∀ x st, Rc x st → Eventually (step1 Host.exe) (fun s => Rc (x + 2) s ∨ J s) st) :
    ∀ m x st, n - x ≤ m → Rc x st → Eventually (step1 Host.exe) J st
  | 0, x, st, hn, h => absurd (hlt x st h) (by omega)
  | m + 1, x, st, hn, h => Eventually.bind (hs x st h) fun _ h1 =>
      h1.elim (copy_run hlt hs m (x + 2) _ (by omega)) fun h2 => .done _ h2

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
