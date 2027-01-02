module

public import ProverAsm.Commit.X64.Rows.CosetRun
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the buffer of the rows built

`buf_run` goes from the end of the cosets' loop (484) to the dispatch (583), or to a failed allocation: the buffer of the
`w` sub-blocks' rows is there, and the job's words are on the frame.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- The words of the rows built: `w` sub-blocks of `2 ^ ls` rows. -/
abbrev totOf (w n ls : Nat) : Nat := w * (n * 2 ^ ls)

section
variable [Host]

/-- **Before the dispatch**: the records of all the cosets, and the block of the rows built at `g 54`. -/
structure RebT (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (L : List (BitVec 64 × Nat)) (cap : Nat) (cs : List Coset) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends RebC rt σ0 m0 N start deep maxG nl n ps
      ((g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)) :: L) g d where
  perm : L.Perm ((g 41, 48 * cap) :: (g 24, 8 * ps.length) :: cs.map Coset.blk)
  cos : Cosets (deep - start) (subsOf ps (N - deep)) (subsOf ps (N - deep)).length cs
  recs : RecsAt d.dmem (g 41) (deep - start) (subsOf ps (N - deep)) cs
  rows : RowsIn d.dmem (deep - start) (subsOf ps (N - deep)) cs
  cap0 : 0 < cap
  len : cs.length ≤ cap
  g42 : g 42 = BitVec.ofNat 64 cap
  g52 : g 52 = BitVec.ofNat 64 cs.length
  g55 : g 55 = BitVec.ofNat 64 (totOf (subsOf ps (N - deep)).length n (N - deep))
  g56 : g 56 = BitVec.ofNat 64 (n * 2 ^ (N - deep))
  g59 : g 59 = BitVec.ofNat 64 ps.length
  g60 : g 60 = BitVec.ofNat 64 (N - deep)
  g61 : g 61 = BitVec.ofNat 64 (2 ^ (N - start))

/-- After the `malloc` of the rows built. -/
def AtNM (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 54 = 0 → Host.refuses) ∧ (g 54 = 0 ∨ ∃ L cap cs, RebT rt σ0 m0 N start deep maxG nl n ps L cap cs g d)

/-- **Before the dispatch.** -/
def AtNT (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L cap cs, RebT rt σ0 m0 N start deep maxG nl n ps L cap cs g d

end

end

public section

/-- `size_fits'` where the code's byte tests are in registers that hold anything above. -/
theorem size_fits'' [Host] {env : Env} {a y : Sym} {s : Nat} (ha : a.eval env = BitVec.ofNat 64 s)
    (hs : 8 * s < 2 ^ 63)
    (h : (SBool.cmp .eq .W8 (.bin .or .W8
      (.bin .merge .W8 y (.ite (.and
        (SBool.not (.cmp .ult .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800)))
        (SBool.not (.cmp .eq .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .shr .W64 a (.lit 61)) (.ite (SBool.not (.cmp .eq .W64 (.bin .shr .W64 a (.lit 61))
        (.lit 0))) (.lit 1) (.lit 0))))
      (.lit 0)).eval env = false) : False := by
  have h1 : (Sym.bin .shr .W64 a (.lit 61)).eval env = 0#64 := size_shr ha hs
  have h2 : (_ || _) = true := size_le ha hs
  have h3 : ∀ b c : Bool, (b || c) = true → (!b && !c) = false := by decide
  have key : ∀ y : BitVec 64, CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 y (BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 (0#64) (BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true := fun y => by
    simp only [CmpOp.apply, BinOp.apply, low, ext, beq_iff_eq]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have hi : i < 8 := hi
    have h0 : ∀ {n : Nat} (x : BitVec n), (BitVec.append x (0#8)).getLsbD i = false := fun x => by
      show (x ++ 0#8).getLsbD i = false
      simp [BitVec.getLsbD_append, hi]
    simp [hi, BitVec.replaceLow]
    exact ⟨h0 _, h0 _⟩
  exact Bool.noConfusion ((show ∀ (x : BitVec 64) (b : Bool), x = 0#64 → b = false →
    (CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (y.eval env) (if b then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 x (if !(CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0)) then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = true by
      rintro _ _ rfl rfl; exact key _) _ _ h1 (h3 _ _ h2) |>.symm.trans h)

theorem and32 {x : Nat} (h : x < 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 x :=
  (by decide +kernel : ∀ y < 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 y)) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 y) x h

/-- The rows built are fewer than `2 ^ 60` words. -/
theorem tot_lt {ps : List Nat} {N deep n : Nat} (hdN : deep ≤ N) (hsort : ps.Pairwise (· ≤ ·))
    (hlt : ∀ q ∈ ps, q < 2 ^ N) (hfit : n * 2 ^ N < 2 ^ 60) :
    totOf (subsOf ps (N - deep)).length n (N - deep) < 2 ^ 60 := by
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (subsOf_le hdN hsort hlt)) ?_
  rwa [Nat.mul_left_comm, ← Nat.pow_add, show deep + (N - deep) = N by omega]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep maxG nl n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {msg : List K} {ps : List Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

sym_walk wNE := run code jtR cutsR 484 nE.S

/-- **The `malloc` of the rows built.** -/
theorem nE_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (htot : totOf (subsOf ps (N - deep)).length n (N - deep) < 2 ^ 60)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nE (AtNE rt σ0 m0 N start deep maxG nl n ps) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nM
      (AtNM rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hc : Std1 nE = true := by decide +kernel
  have hstd := hW1.std7' hS hc hA
  obtain ⟨L, cap, cs, hI⟩ := hA.p
  have hN := hW.N_le
  have hdN := hW.deep_le
  have hsd := hW.start_le
  have hw0 : 0 < (subsOf ps (N - deep)).length := dedupConsec_pos (by simpa using hW1.ps0)
  have hsl0 : 0 < n * 2 ^ (N - deep) := Nat.mul_pos hW1.n0 (Nat.two_pow_pos _)
  have hsl : n * 2 ^ (N - deep) ≤ totOf (subsOf ps (N - deep)).length n (N - deep) := Nat.le_mul_of_pos_left _ hw0
  have fx : ∀ {j : Nat} {v : BitVec 64},
      (j, v) ∈ fixR N start deep maxG nl n ps.length (subsOf ps (N - deep)).length → g j = v := fun h => hI.fix _ h
  have g22 : g 22 = BitVec.ofNat 64 n := fx (by simp [fixR, fixN])
  have g23 : g 23 = BitVec.ofNat 64 (N - deep) := fx (by simp [fixR, fixN])
  have g28 : g 28 = BitVec.ofNat 64 (subsOf ps (N - deep)).length := fx (by simp [fixR, fixN])
  have g57 : g 57 = BitVec.ofNat 64 (N - start) := fx (by simp [fixR, fixN])
  have e60 : (Sym.bin .and .W32 (.un .trunc .W32 (.var 23)) (.lit 63)).eval (nE.envAt k g st.data) =
      BitVec.ofNat 64 (N - deep) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 23)) (BitVec.ofNat 64 63) = _
    rw [g23]
    exact and32 (by omega)
  have e56 : (Sym.bin .shl .W64 (.var 22) (.bin .and .W32 (.un .trunc .W32 (.var 23)) (.lit 63))).eval
      (nE.envAt k g st.data) = BitVec.ofNat 64 (n * 2 ^ (N - deep)) := by
    show BinOp.apply .shl .W64 (g 22) (Sym.eval _ _) = _
    rw [e60, g22]
    exact ProverX64V3Clmul.Ntt.Transform.shl_nat (by omega) (by omega)
  have e55 : (Sym.bin .mul .W64 (.var 28) (.bin .shl .W64 (.var 22) (.bin .and .W32 (.un .trunc .W32 (.var 23))
      (.lit 63)))).eval (nE.envAt k g st.data) =
        BitVec.ofNat 64 (totOf (subsOf ps (N - deep)).length n (N - deep)) :=
    mul_ev (env := nE.envAt k g st.data) (a := .var 28) g28 e56
  have e61 : (Sym.bin .shl .W64 (.lit 1) (.var 57)).eval (nE.envAt k g st.data) = BitVec.ofNat 64 (2 ^ (N - start)) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (g 57) = _
    rw [g57, ProverX64V3Clmul.Ntt.Transform.shl_nat (by omega) (by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), Nat.one_mul]
  have e8 := mul_ev (b := .lit 8) (n := 8) e55 rfl
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNE ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, trivial⟩
  · have h := (zero_test _ hc1.1).mp rfl
    rw [e8] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · refine malloc_held hC hW1.al hSr hmal hA hc hstd (no_reg (by decide)) hI.df hI.blks hm hpc (B := nM) rfl rfl
      (z := 8 * totOf (subsOf ps (N - deep)).length n (N - deep)) (by
        rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rfl, e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mul_comm]) (by omega)
      (σs := [(55, .bin .mul .W64 (.var 28) (.bin .shl .W64 (.var 22) (.bin .and .W32 (.un .trunc .W32 (.var 23))
          (.lit 63)))), (56, .bin .shl .W64 (.var 22) (.bin .and .W32 (.un .trunc .W32 (.var 23)) (.lit 63))),
        (59, .load 6 0 8), (60, .bin .and .W32 (.un .trunc .W32 (.var 23)) (.lit 63)),
        (61, .bin .shl .W64 (.lit 1) (.var 57))]) (j := 54) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (by decide +kernel) fun d2 g' hg' hdf2 hs hres => ?_
    refine ⟨fun h0 => ProverAsm.Runtime.cause_of_null hres h0, ?_⟩
    rcases hres with ⟨h0, -⟩ | ⟨h0, hb⟩
    · exact .inl h0
    have hk : ∀ j ∈ keepI, g' j = g j := fun j hj => by
      subst hg'
      exact ghostsKept_gC (js := keepI) (by decide +kernel) hj
    have h24 : g' 24 = g 24 := hk 24 (by decide)
    have h41 : g' 41 = g 41 := hk 41 (by decide)
    have hl : ∀ {j : Nat} {y : Sym} {v : BitVec 64}, g' j = y.eval (nE.envAt k g st.data) →
        y.eval (nE.envAt k g st.data) = v → g' j = v := fun h1 h2 => h1.trans h2
    exact .inr ⟨L, cap, cs,
      { toRebC := hI.toRebC.move hs hI.mem hb (List.mem_cons_of_mem _ hI.mem) hdf2 fun j hj =>
          hk j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
        perm := by rw [h24, h41]; exact hI.perm
        cos := hI.cos
        recs := by
          rw [h41]
          refine hI.recs.move fun t ht => hs (g 41, 48 * cap) (hI.perm.mem_iff.mpr List.mem_cons_self) _ ?_
          have := hI.len
          dsimp only
          omega
        rows := hI.rows.same hs fun c hc => hI.perm.mem_iff.mpr
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))
        cap0 := hI.cap0
        len := hI.len
        g42 := (hk 42 (by decide)).trans hI.g42
        g52 := (hk 52 (by decide)).trans hI.g52
        g55 := hl (by subst hg'; rfl) e55
        g56 := hl (by subst hg'; rfl) e56
        g59 := hl (by subst hg'; rfl) (hW1.arg_load hS hc hA)
        g60 := hl (by subst hg'; rfl) e60
        g61 := hl (by subst hg'; rfl) e61 }⟩
  · exact (size_fits'' e55 (by omega) hc1.1).elim

sym_walk wNM := run code jtR [583] 558 nM.S

/-- **The buffer is there, and the job's words are on the frame.** -/
theorem nM_step (hp : Placed code k) (hS : 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nM (AtNM rt σ0 m0 N start deep maxG nl n ps) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nT
      (AtNT rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) st := by
  have hc : Std1 nM = true := by decide +kernel
  refine At2.walk hp hA (cuts := [583]) (jt := jtR) wNM ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, hc0, hpc⟩ => ?_, trivial⟩
  · have h0 : g 54 ≠ 0 := fun h => by
      have h1 := ht.1
      change (!_) = true at h1
      rw [Bool.not_eq_true'] at h1
      have := (zero_test (env := nM.envAt k g st.data) (.var 54) h1).mpr h
      cases this
    obtain ⟨L, cap, cs, hT⟩ := hA.p.2.resolve_left h0
    have hok : edgeOk2 [] nM nT 7 wNM.S0 [(0, 0, 608)] = true := by decide +kernel
    obtain ⟨h1, hs⟩ := hT.toRebC.leaf hW hS hA hc (by decide) hm (edgeOk2_within hok)
      (g' := gOf [] (nM.envAt k g st.data)) fun j hj => ghostsKept_gOf (by decide +kernel) hj
    have hsL : SameBlks L st.data.dmem st1.data.dmem := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    refine .done _ (.inr ⟨_, to_edge (B := nT) hA hc hm hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
      (by decide +kernel) (al := []) rfl (fun p hp => by cases hp) (fresh2_none (by decide))
      ⟨L, cap, cs, { hT with
        toRebC := h1
        recs := hT.recs.move fun t ht => hsL (g 41, 48 * cap) (hT.perm.mem_iff.mpr List.mem_cons_self) _ ?_
        rows := hT.rows.same hsL fun c hc => hT.perm.mem_iff.mpr
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))) }⟩⟩)
    have := hT.len
    dsimp only
    omega
  · exact .done _ (.inl (.of_raw hpc.1 (by
      rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
      decide) (hA.p.1 ((zero_test (.var 54) ((Bool.not_eq_false' _).mp hc0.1)).mp rfl))))

/-- **From the last record to the dispatch.** -/
theorem buf_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (htot : totOf (subsOf ps (N - deep)).length n (N - deep) < 2 ^ 60)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nE (AtNE rt σ0 m0 N start deep maxG nl n ps) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nT
      (AtNT rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) st :=
  Eventually.bind (nE_step hp hmal hSr hW htot hA) fun _ ⟨_, h⟩ => nM_step hp (by omega) hW h

end

end

end ProverAsm.Commit.X64.Rows
