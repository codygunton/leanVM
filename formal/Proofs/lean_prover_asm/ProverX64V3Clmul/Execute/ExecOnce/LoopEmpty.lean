module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopPut
import ProverX64V3Clmul.Execute.ExecOnce.Steps2
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a lookup in the empty `stream_of` (670 to 612)

Before its first insert `stream_of` has no block: its control bytes are hashbrown's static group of sixteen `EMPTY`
bytes, its mask is zero.

- `TabE`: that table; the static group is an area of the entry;
- `lookup_empty`: the lookup reads the group once and misses.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **The empty table** at the static group `ctrl`. -/
structure TabE (c : Call) (M : DataMem → Prop) (ctrl : BitVec 64) (t : HashTable.RawTable String Nat)
    (tm : String → Option Nat) : Prop where
  rep : t.Rep strFoldHash tm
  mask : t.mask = 0
  area : c.fr.Area ctrl 16
  res : Apart ctrl 16 c.res 296
  vec : Apart ctrl 16 c.vec 24
  bytes : ∀ d, M d → ∀ j < 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)

end

public section

theorem ok_E : edgeOk2 σFin h670 p525s 12 wk670.S0 lim0 = true ∧ edgeOk2 [] p525s c612 12 wk525.S0 lim0 = true :=
  ok_p525sF

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem p525s_ro : ∀ j, j ∈ baseRo ∨ (10 ≤ j ∧ j < p525s.rs.length) → j ∈ p525s.ro := by
  rintro j (h | ⟨h1, h2⟩)
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · have h3 : j < 13 := h2
    rcases (by omega : j = 10 ∨ j = 11 ∨ j = 12) with rfl | rfl | rfl <;> decide

variable {X : Region} {o : Nat} {e p ctrl : BitVec 64} {s : String} {v : Nat} {t : HashTable.RawTable String Nat}
  {tm : String → Option Nat}

/-- **A name looked up in the empty table**, from its bytes' hash (670): not there (612). -/
theorem lookup_empty (hp : Placed code k) (he : Entry c) (H : NmH c bl M X o e p s) (hT : TabE c M ctrl t tm)
    (h62 : g1 62 = ctrl) (h63 : g1 63 = BitVec.ofNat 64 t.mask)
    (hv : ∀ d, M d → WordAt d (e + BitVec.ofNat 64 16) 8 v) (hA : AtD k c D h670 (P670 c g0 g1 bl M e p s) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ tm s = none ∧ ∃ g', NamG g1 e p s v g' ∧
      AtD k c D c612 (PAft c g0 bl M) g' st') st := by
  have hP : P670 c g0 g1 bl M e p s g st.data := hA.p
  obtain ⟨k0, k1⟩ := ok_E
  have hempty : ∀ j < 16, t.ctrl j = HashTable.ctrlEmpty := fun j hj ↦ (hT.rep.empty hT.mask).2.2 j (by omega)
  have hfull : ∀ i, i ≤ t.mask → ¬ t.Full i := fun i hi hf ↦ by
    have h0 : i = 0 := by
      rw [hT.mask] at hi
      omega
    have hf' : (t.ctrl i).toNat < 0x80 := hf
    rw [h0, hempty 0 (by decide)] at hf'
    exact absurd hf' (by decide)
  have hnone : tm s = none := by
    cases hs : tm s with
    | none => rfl
    | some w =>
      obtain ⟨n, -, j, -, hf, -⟩ := hT.rep.reach s w hs
      exact absurd hf (hfull _ Nat.and_le_right)
  -- 670
  have hf : hfS.eval (h670.envAt k g st.data) = BitVec.ofNat 64 (strFoldHash s) :=
    hfS_eval (E := h670.envAt k g st.data) hP.st
  have hb12 : (h670.envAt k g st.data).base 12 = e :=
    (Env.base_eq (show (h670.envAt k g st.data).regions[12]? = some (g 73, 24) from rfl)).trans hP.gh.ent
  have l16 : (h670.envAt k g st.data).load 12 16 8 = BitVec.ofNat 64 v := load12 hb12 rfl (hv _ hP.mem)
  have k62 : g 62 = ctrl := (hP.gh.keep 62 (by decide)).trans h62
  have k63 : g 63 = 0 := ((hP.gh.keep 63 (by decide)).trans h63).trans (by rw [hT.mask]; rfl)
  have hoff : ∀ j, j < 97 ∨ j = 120 → gOf σFin (h670.envAt k g st.data) j = g j := fun j hj ↦ by
    rcases hj with h | rfl
    · exact gOf_below (n := 97) (by decide) h
    · exact gOf_off rfl
  have h99 : gOf σFin (h670.envAt k g st.data) 99 = BitVec.ofNat 64 (strFoldHash s) := (gOf_at rfl).trans hf
  have h123 : gOf σFin (h670.envAt k g st.data) 123 = BitVec.ofNat 64 v :=
    (gOf_at (x := .load 12 16 8) rfl).trans l16
  have h121 : gOf σFin (h670.envAt k g st.data) 121 = e + BitVec.ofNat 64 24 := by
    refine (gOf_at (x := .bin .add .W64 (.lit 24) (.var 73)) rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 73) = _
    rw [hP.gh.ent]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have hand : ∀ x : BitVec 64, x &&& 0 = 0 := fun x ↦ BitVec.and_zero
  have h124 : gOf σFin (h670.envAt k g st.data) 124 = ctrl := by
    refine (gOf_at (x := .bin .add .W64 (.var 62) (.bin .and .W64 hfS (.var 63))) rfl).trans ?_
    show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (hfS.eval (h670.envAt k g st.data)) (g 63)) = _
    rw [k62, k63]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hand]
    exact BitVec.add_zero _
  have hN : NamG g1 e p s v (gOf σFin (h670.envAt k g st.data)) :=
    { gh :=
        { keep := fun j hj ↦ (hoff j (.inl (by omega))).trans (hP.gh.keep j hj)
          fin := (hoff 120 (.inr rfl)).trans hP.gh.fin
          ent := (hoff 73 (.inl (by decide))).trans hP.gh.ent
          len := (hoff 94 (.inl (by decide))).trans hP.gh.len
          ptr := (hoff 96 (.inl (by decide))).trans hP.gh.ptr }
      hash := h99
      next := h121
      cnt := h123 }
  have h62' := (hoff 62 (.inl (by decide))).trans k62
  have h63' := (hoff 63 (.inl (by decide))).trans k63
  -- the static group's window
  have hwin : ∀ r, 12 ≤ r → ∀ b n, (p525s.regions (gOf σFin (h670.envAt k g st.data)))[r]? = some (b, n) →
      c.fr.Area b n ∧ Apart b n c.res 296 ∧ Apart b n c.vec 24 := fun r h12 b n hb ↦ by
    have h13 : r < 13 := by
      by_contra hc
      rw [Cut.regions_get, List.getElem?_eq_none (show p525s.rs.length ≤ r by show 13 ≤ r; omega)] at hb
      cases hb
    obtain rfl : r = 12 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (gOf σFin (h670.envAt k g st.data) 124, 16) = some (b, n) from hb))
    rw [h124]
    exact ⟨hT.area, hT.res, hT.vec⟩
  refine At2.walk hp hA wk670 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hB := edge_D he (A := h670) (B := p525s) (mA := [(73, 24)]) (mB := [(124, 16)]) rfl rfl rfl rfl rfl rfl
    (σ := σFin) (by decide) k0 hA hP.toPAft H.held hm hpc
    (fun _ hkm ↦ fresh_area he (B := p525s) (more := [(52, 32), (156, 16), (124, 16)]) rfl p525s_ro rfl (p := 12)
      (by decide) ((hoff 17 (.inl (by decide))).trans hA.fixed.base_eq)
      ((hoff Reg64.rdi.idx (.inl (by decide))).trans (hA.fixed.regs .rdi))
      ((hoff Reg64.r9.idx (.inl (by decide))).trans (hA.fixed.regs .r9)) hwin hkm)
    (fun q hq ↦ by
      generalize gOf σFin (h670.envAt k g st.data) = g' at h62' h63' h124 ⊢
      simp only [p525s, p525, both, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (g' 62) (BinOp.apply .and .W64 (g' 97) (g' 63)) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h62', h63', h124, hand]
        exact BitVec.add_zero _
      · refine Eq.trans ?_ (BitVec.add_zero _).symm
        show BinOp.apply .add .W64 (BinOp.apply .and .W64 (g' 97) (g' 63)) (g' 62) = g' 124
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h62', h63', h124, hand]
        exact BitVec.zero_add _)
  generalize gOf σFin (h670.envAt k g st.data) = g2 at hN h124 hB
  -- 525, over the static group
  have hP2 : PAft c g0 bl M g2 st1.data := hB.p
  have b2 : (p525s.envAt k g2 st1.data).base 12 = ctrl :=
    (Env.base_eq (show (p525s.envAt k g2 st1.data).regions[12]? = some (g2 124, 16) from rfl)).trans h124
  have hbytes : ∀ j < 16, byteV (p525s.envAt k g2 st1.data) grp12 j = (t.ctrl j).toNat := fun j hj ↦
    grp12_byte b2 rfl (hT.bytes _ hP2.mem j hj) hj
  have hpos : t.probeAt (strFoldHash s) 0 = 0 := by
    have := probeAt_le t (strFoldHash s) 0
    rw [hT.mask] at this
    omega
  have hbytes' : ∀ j < 16, byteV (p525s.envAt k g2 st1.data) grp12 j = (grpB t s 0 j).toNat := fun j hj ↦ by
    rw [hbytes j hj]
    unfold grpB
    rw [hpos, Nat.zero_add]
  have hgE : ∀ j < 16, grpB t s 0 j = HashTable.ctrlEmpty := fun j hj ↦ by
    unfold grpB
    rw [hpos, Nat.zero_add]
    exact hempty j hj
  have hhit := hitS_testBit (E := p525s.envAt k g2 st1.data) hbytes' hN.hash
  have hh0 : (hitS.eval (p525s.envAt k g2 st1.data)).toNat = 0 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [hhit, Nat.zero_testBit]
    by_cases hi : i < 16
    · have hne : grpB t s 0 i ≠ HashTable.h2 (strFoldHash s) := fun h ↦ by
        have h1 := HashTable.RawTable.h2_lt (strFoldHash_lt s)
        rw [← h, hgE i hi] at h1
        exact absurd h1 (by decide)
      rw [decide_eq_false hne, Bool.and_false]
    · rw [decide_eq_false hi, Bool.false_and]
  have hemp0 : (empS.eval (p525s.envAt k g2 st1.data)).toNat ≠ 0 := fun h ↦
    (empS_zero (E := p525s.envAt k g2 st1.data) hbytes').mp h 0 (by decide) (hgE 0 (by decide))
  have hzh := (zeroS_eval (E := p525s.envAt k g2 st1.data) (M := hitS) hitS_lt).trans (decide_eq_true hh0)
  have hze := (zeroS_eval (E := p525s.envAt k g2 st1.data) (M := empS) empS_lt).trans (decide_eq_false hemp0)
  have hnot : (SBool.not (zeroS empS)).eval (p525s.envAt k g2 st1.data) = true := congrArg (!·) hze
  have hw : run code jt cuts4 p525s.i p525s.S = _ := wk525C
  refine At2.walk hp hB hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd (hnot.symm.trans hc.1) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (hzh.symm.trans hc.1) (by decide), trivial⟩
  have hB2 := edge_D he (A := p525s) (B := c612) (mA := [(124, 16)]) (mB := []) rfl rfl rfl rfl rfl rfl
    (σ := []) (by decide) k1 hB hP2 H.held hm hpc (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)
  have hg0 : gOf [] (p525s.envAt k g2 st1.data) = g2 := funext fun _ ↦ rfl
  rw [hg0] at hB2
  exact .done _ ⟨hnone, g2, hN, hB2⟩

#guard_axioms lookup_empty

end

end ProverX64V3Clmul.Execute.ExecOnce
