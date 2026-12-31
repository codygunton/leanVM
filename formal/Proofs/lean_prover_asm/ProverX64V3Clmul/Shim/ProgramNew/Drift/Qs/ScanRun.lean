module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.ScanP

/-!
# `quicksort`: the two partitions' scans, run

`scan1` (the first partition, the pivot right) and `scan2` (the equal one, the pivot left): from the
partition's start to after `memcpy` of the left part. The bounds check on the scratch's length holds.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverX64V3Clmul.Isa.FieldKClosure04
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

theorem c_ps1 : WCut ps1 [] [] := wcut_q _ _ _ _ _ _
theorem c_pi1 : WCut pi1 [(30, 32), (27, 32)] [(.var 30, 2, 0), (.var 27, 3, 0)] := wcut_q _ _ _ _ _ _
theorem c_s1 : WCut s1 [(30, 32), (37, 32)] [(.var 30, 2, 0), (add64 (.var 35) (.var 36), 3, 0)] :=
  wcut_q _ _ _ _ _ _
theorem c_j1 : WCut j1 [] [] := wcut_q _ _ _ _ _ _
theorem c_pv1 : WCut pv1 [(30, 32), (37, 32)]
    [(.var 30, 2, 0), (add64 (.var 31) (shl5 (.var 32)), 3, 32)] := wcut_q _ _ _ _ _ _
theorem c_cl1 : WCut cl1 [] [] := wcut_q _ _ _ _ _ _
theorem c_ps2 : WCut ps2 [] [] := wcut_q _ _ _ _ _ _
theorem c_pi2 : WCut pi2 [(30, 32), (27, 32)] [(.var 30, 2, 0), (.var 27, 3, 0)] := wcut_q _ _ _ _ _ _
theorem c_s2 : WCut s2 [(30, 32), (37, 32)] [(.var 30, 2, 0), (add64 (.var 35) (.var 36), 3, 0)] :=
  wcut_q _ _ _ _ _ _
theorem c_j2 : WCut j2 [] [] := wcut_q _ _ _ _ _ _
theorem c_pv2 : WCut pv2 [(30, 32), (37, 32)]
    [(.var 30, 2, 0), (add64 (.var 3) (shl5 (.var 32)), 3, 0)] := wcut_q _ _ _ _ _ _
theorem c_cl2 : WCut cl2 [] [] := wcut_q _ _ _ _ _ _

/-- The first partition's pivot slot, `32` bytes below the alias's address. -/
theorem pv1_al [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : g 37 = BinOp.apply .add .W64
      (BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 5)))
      (BitVec.ofNat 64 18446744073709551584)) :
    (add64 (.var 31) (shl5 (.var 32))).eval (pv1.envAt k g d) =
      (pv1.envAt k g d).base 3 + BitVec.ofInt 64 32 := by
  rw [Kit.base_of (B := pv1) (r := 3) (j := 37) (n := 32) rfl, h, ad _ (BitVec.ofNat 64 18446744073709551584), lit32,
    show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, neg_add_cancel_right]
  rfl

/-! ## The first partition's -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {st : MachineState} {t : Nat}

/-- An entry compared. -/
theorem pi1_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0) {i : Nat}
    (h : AtQ rt σ S m0 k pi1 (PPi false m0 xs rm L A cur B t i) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k s1 (PSt false m0 xs rm L A cur B t i)) st := by
  obtain ⟨g, hA⟩ := h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wPi1 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ (pi_st hb hS hK c_pi1 c_s1 hA hm hpc okPiS1 fr_Pi10 wPi_cf.1 ?_), trivial⟩
  refine ⟨(SBool.cmp .ult .W64 (.load 2 24 8) (.load 3 24 8)).eval (pi1.envAt k g st.data), (Bool.bne_false _).symm, ?_⟩
  rfl

/-- An entry stored. -/
theorem s1_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) {i : Nat} (h : AtQ rt σ S m0 k s1 (PSt false m0 xs rm L A cur B t i) st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k pi1 (PPi false m0 xs rm L A cur B t (i + 1)) s ∨
      AtQ rt σ S m0 k j1 (PJn false m0 xs rm L A cur B t) s) st := by
  obtain ⟨g, hA⟩ := h
  have hf : ∀ s : MachineState, Match (s1.envAt k g st.data) wS1.S0 s.data → _ := fun s hm =>
    st_facts hb hS hK h14 c_s1 hA hm st_S10 (g' := gOf σN1 (s1.envAt k g st.data)) rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (fun b n hcf hn hlt =>
        (cnt_cf (c := st.data.status.cf) hn hlt).trans (by rw [hcf]; cases b <;> rfl)) rfl
  exact At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wS1 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (st_pi hb hS c_s1 c_pi1 hA hm hpc okS1Pi rfl rfl (hf s hm) hc.1)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (st_jn hb hS c_s1 c_j1 hA hm hpc okS1J rfl (hf s hm) hc.1)), trivial⟩

/-- A segment. -/
theorem ps1_run (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) (h : AtQ rt σ S m0 k ps1 (PPs false m0 xs rm L A cur B t) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k j1 (PJn false m0 xs rm L A cur B t)) st := by
  obtain ⟨g, hA⟩ := h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wPs1 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (ps_jn hb hS hK c_ps1 c_j1 hA hm hpc okPsJ1 fr_Ps10 hc.1),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨i, h1⟩ := ps_pi hb hS hK c_ps1 c_pi1 hA hm hpc okPsPi1 fr_Ps10 hc.1
  exact scan_run (Pi := fun i => AtQ rt σ S m0 k pi1 (PPi false m0 xs rm L A cur B t i))
    (fun _ _ ⟨_, h⟩ => h.p.2.2.2.2.2.1) (fun _ _ h => pi1_step hp hS hb hK h)
    (fun _ _ h => s1_step hp hS hb hK h14 h) _ i s le_rfl h1

/-- **The first partition's scan**, and `memcpy` of its left part. -/
theorem scan1 (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) (hcpy : MemcpySpec rt (S - F))
    (h : AtQ rt σ S m0 k p0 (PP0 m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k cl1 (PCl false m0 xs rm L A cur B)) st := by
  -- at the end of the last segment
  have last : ∀ s, AtQ rt σ S m0 k ps1 (PPs false m0 xs rm L A cur B cur.length) s →
      Eventually (step1 Host.exe) (AtQ rt σ S m0 k cl1 (PCl false m0 xs rm L A cur B)) s := fun s h => by
    refine Eventually.bind (ps1_run hp hS hb hK h14 h) fun s1 ⟨g, hA⟩ => ?_
    refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wJ1 ⟨rfl, trivial, trivial⟩
      ⟨fun s ⟨hm, hc, hpc⟩ => jn_cl hb hS hK hcpy c_j1 c_cl1 hA hm hpc rfl okJ1Cl fr_J10 wJ1_call hc.1,
        fun s ⟨_, hc, _⟩ => ?_, trivial⟩
    obtain ⟨-, -, -, -, -, pp, X, Y, h, -⟩ := hA.p
    have hc1 : CmpOp.apply .eq .W64 (g 29) (g 21) = false := hc.1
    rw [eqN h.tgt h.loop.len, decide_eq_false_iff_not] at hc1
    exact absurd rfl hc1
  -- the first segment
  obtain ⟨g, hA⟩ := h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wP0 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · obtain ⟨-, -, -, -, -, hlc, -⟩ := hA.p
    have hl := hlc.size
    have hc1 : CmpOp.apply .ult .W64 (g 2) (g 21) = true := hc.1
    rw [ultN (x := g 2) (i := Kn m0) (congrArg BitVec.toNat (hA.fixed.regs .rcx)) hlc.len, decide_eq_true_eq] at hc1
    omega
  obtain ⟨t, h1⟩ := p_ps (side := false) hb hS c_p0 c_ps1 hA hm hpc okP0Ps fr_P01
  refine Eventually.bind (ps1_run hp hS hb hK h14 h1) fun s1 ⟨g, hA⟩ => ?_
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wJ1 ⟨rfl, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => jn_cl hb hS hK hcpy c_j1 c_cl1 hA hm hpc rfl okJ1Cl fr_J10 wJ1_call hc.1,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  -- the pivot's turn
  have h2 : ∃ g, At2 k m0 F (Kit.Out F σ S m0) (Hv m0) pv1
      (Kit.Pq F rt σ S m0 pv1 (PPv false m0 xs rm L A cur B)) g s :=
    jn_pv hb hS hK c_j1 c_pv1 hA hm hpc okJ1Pv rfl fr_J11
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      (fun x y _ h31 h32 hxy => by
          show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 5)))
            (BitVec.ofNat 64 18446744073709551584) = _
          rw [shN h32, h31, addR rfl, ite_eq_right (by decide)]
          exact subR (by omega))
        ⟨al0 rfl rfl, pv1_al rfl, trivial⟩ hc.1
  obtain ⟨g2, hA2⟩ := h2
  exact At2.walk hp hA2 (cuts := cutsP) (jt := jumpTable code) wPv1 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => last s (pv_ps hb hS hK h14 c_pv1 c_ps1 hA2 hm hpc okPv1 rfl st_Pv10
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl rfl
      (fun n hn _ => hn.trans (by rw [ite_eq_right (by decide), Nat.add_zero]))), trivial⟩

end

/-! ## The equal partition's -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {st : MachineState} {t : Nat}

/-- An entry compared. -/
theorem pi2_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0) {i : Nat}
    (h : AtQ rt σ S m0 k pi2 (PPi true m0 xs rm L A cur B t i) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k s2 (PSt true m0 xs rm L A cur B t i)) st := by
  obtain ⟨g, hA⟩ := h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wPi2 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ (pi_st hb hS hK c_pi2 c_s2 hA hm hpc okPiS2 fr_Pi20 wPi_cf.2 ?_), trivial⟩
  refine ⟨!(SBool.cmp .ult .W64 (.load 3 24 8) (.load 2 24 8)).eval (pi2.envAt k g st.data), by simp, ?_⟩
  rfl

/-- An entry stored. -/
theorem s2_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) {i : Nat} (h : AtQ rt σ S m0 k s2 (PSt true m0 xs rm L A cur B t i) st) :
    Eventually (step1 Host.exe) (fun s => AtQ rt σ S m0 k pi2 (PPi true m0 xs rm L A cur B t (i + 1)) s ∨
      AtQ rt σ S m0 k j2 (PJn true m0 xs rm L A cur B t) s) st := by
  obtain ⟨g, hA⟩ := h
  have hf : ∀ s : MachineState, Match (s2.envAt k g st.data) wS2.S0 s.data → _ := fun s hm =>
    st_facts hb hS hK h14 c_s2 hA hm st_S20 (g' := gOf σN2 (s2.envAt k g st.data)) rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (fun b n hcf hn hlt =>
        (cnt_nc (c := st.data.status.cf) hn hlt).trans (by rw [hcf]; cases b <;> rfl)) rfl
  exact At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wS2 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (st_pi hb hS c_s2 c_pi2 hA hm hpc okS2Pi rfl rfl (hf s hm) hc.1)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (st_jn hb hS c_s2 c_j2 hA hm hpc okS2J rfl (hf s hm) hc.1)), trivial⟩

/-- A segment. -/
theorem ps2_run (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) (h : AtQ rt σ S m0 k ps2 (PPs true m0 xs rm L A cur B t) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k j2 (PJn true m0 xs rm L A cur B t)) st := by
  obtain ⟨g, hA⟩ := h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wPs2 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (ps_jn hb hS hK c_ps2 c_j2 hA hm hpc okPsJ2 fr_Ps20 hc.1),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨i, h1⟩ := ps_pi hb hS hK c_ps2 c_pi2 hA hm hpc okPsPi2 fr_Ps20 hc.1
  exact scan_run (Pi := fun i => AtQ rt σ S m0 k pi2 (PPi true m0 xs rm L A cur B t i))
    (fun _ _ ⟨_, h⟩ => h.p.2.2.2.2.2.1) (fun _ _ h => pi2_step hp hS hb hK h)
    (fun _ _ h => s2_step hp hS hb hK h14 h) _ i s le_rfl h1

/-- **The equal partition's scan**, and `memcpy` of its left part. -/
theorem scan2 (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (hK : xs.length ≤ Kn m0)
    (h14 : xs.length ≤ 2 ^ 14) (hcpy : MemcpySpec rt (S - F))
    (h : AtQ rt σ S m0 k e0 (PP0 m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k cl2 (PCl true m0 xs rm L A cur B)) st := by
  -- at the end of the last segment
  have last : ∀ s, AtQ rt σ S m0 k ps2 (PPs true m0 xs rm L A cur B cur.length) s →
      Eventually (step1 Host.exe) (AtQ rt σ S m0 k cl2 (PCl true m0 xs rm L A cur B)) s := fun s h => by
    refine Eventually.bind (ps2_run hp hS hb hK h14 h) fun s1 ⟨g, hA⟩ => ?_
    refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wJ2 ⟨rfl, trivial, trivial⟩
      ⟨fun s ⟨hm, hc, hpc⟩ => jn_cl hb hS hK hcpy c_j2 c_cl2 hA hm hpc rfl okJ2Cl fr_J20 wJ2_call hc.1,
        fun s ⟨_, hc, _⟩ => ?_, trivial⟩
    obtain ⟨-, -, -, -, -, pp, X, Y, h, -⟩ := hA.p
    have hc1 : CmpOp.apply .eq .W64 (g 29) (g 21) = false := hc.1
    rw [eqN h.tgt h.loop.len, decide_eq_false_iff_not] at hc1
    exact absurd rfl hc1
  -- the first segment
  obtain ⟨g, hA⟩ := h
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wE0 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · obtain ⟨-, -, -, -, -, hlc, -⟩ := hA.p
    have hl := hlc.size
    have hc1 : CmpOp.apply .ult .W64 (g 2) (g 21) = true := hc.1
    rw [ultN (x := g 2) (i := Kn m0) (congrArg BitVec.toNat (hA.fixed.regs .rcx)) hlc.len, decide_eq_true_eq] at hc1
    omega
  obtain ⟨t, h1⟩ := p_ps (side := true) hb hS c_e0 c_ps2 hA hm hpc okE0Ps fr_E01
  refine Eventually.bind (ps2_run hp hS hb hK h14 h1) fun s1 ⟨g, hA⟩ => ?_
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wJ2 ⟨rfl, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => jn_cl hb hS hK hcpy c_j2 c_cl2 hA hm hpc rfl okJ2Cl fr_J20 wJ2_call hc.1,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  -- the pivot's turn
  have h2 : ∃ g, At2 k m0 F (Kit.Out F σ S m0) (Hv m0) pv2
      (Kit.Pq F rt σ S m0 pv2 (PPv true m0 xs rm L A cur B)) g s :=
    jn_pv hb hS hK c_j2 c_pv2 hA hm hpc okJ2Pv rfl fr_J21
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      (fun x y h3 _ h32 _ => by
          show BinOp.apply .add .W64 (g 3) (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 5)) = _
          rw [shN h32, h3, ite_eq_left rfl]
          exact addR (by omega))
        ⟨al0 rfl rfl, al0 (j := 37) rfl rfl, trivial⟩ hc.1
  obtain ⟨g2, hA2⟩ := h2
  exact At2.walk hp hA2 (cuts := cutsP) (jt := jumpTable code) wPv2 ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => last s (pv_ps hb hS hK h14 c_pv2 c_ps2 hA2 hm hpc okPv2 rfl st_Pv20
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl rfl
      (fun n hn hlt => (cnt_cf (c := true) hn hlt).trans rfl)), trivial⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
