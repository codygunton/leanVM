import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.OwnKit
import ProverAsm.Heavy

/-!
# The owners of a side: one block

For each of the 167 sources the code writes the owner of the block, 24 bytes. `own_push`: a turn of the loop of the push side; `own_side`: of the other two.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape Buf)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

theorem lim_own : ∀ v < 8, (BusTables.limOk 24 (eBlk1 v) = true ∧ ((eBlk1 v).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true) ∧
    ∀ s < 3, 0 < s → BusTables.limOk 24 (eBlk s v) = true ∧ ((eBlk s v).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true := by decide +kernel

theorem okBlk {s v : Nat} (hs : s = 1 ∨ s = 2) (hv : v < 8) : ∃ cs, walkOkJ jt cs (cBlk s v) (eBlk s v) = true := by
  rcases hs with rfl | rfl
  · exact ⟨_, okBlkB v hv⟩
  · exact ⟨_, okBlkC v hv⟩

theorem side_facts {s : Nat} (hs : s = 1 ∨ s = 2) : sideN s ≤ 59 ∧ 0 < sideN s ∧ sideO s + sideN s ≤ 167 ∧ s < 3 ∧ 0 < s := by rcases hs with rfl | rfl <;> decide

/-- Two offsets of one address are equal only if they are the same number. -/
theorem off_inj {p : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : p + BitVec.ofNat 64 x = p + BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp h)
  rwa [ofNat_lt hx, ofNat_lt hy] at this

/-- One more, as the code adds it. -/
theorem succ_eval [Host] {E : Env} {g j : Nat} (h : (Sym.var g).eval E = BitVec.ofNat 64 j) : (ad (.var g) (BusInputs.L 1)).eval E = BitVec.ofNat 64 (j + 1) := by
  refine (bv_add64 _ _).trans ?_
  rw [h, BitVec.ofNat_add]
  rfl

theorem last_iff [Host] {E : Env} {n g j : Nat} {b : Bool} (h : (isE (BusInputs.L n) (ad (.var g) (BusInputs.L 1))).eval E = b) (hg : (Sym.var g).eval E = BitVec.ofNat 64 j) (hn : n < 2 ^ 64) (hj : j + 1 < 2 ^ 64) : b = true ↔ j + 1 = n := by
  rw [isE_iff h, succ_eval hg, show (BusInputs.L n).eval E = BitVec.ofNat 64 n from rfl]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg BitVec.toNat h
  rw [ofNat_lt hn, ofNat_lt hj] at this
  exact this.symm

section
variable [Host] {dx : DataMem} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Ow" => Ows rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtP" => AtPush (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)
local notation "AtS" => AtSide (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 1600000 in
/-- **A turn of the loop over the push side's sources.** -/
theorem own_push (hpl : Placed peCode k) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {bp q : BitVec 64} {j : Nat} (hj : j < 59) (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true) (A : AtP dx Xs bp q σ' own ws j st) (hpc : st.pc = Host.addrOf (k + 4401))
    (next : ∀ st', AtP dx Xs bp q σ' own ws (j + 1) st' → st'.pc = Host.addrOf (k + if j + 1 = 59 then 4417 else 4401) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := A.ow.now
  have hne : (q, 1416) ≠ (bp, 2672) := fun e ↦ (List.nodup_cons.mp N.nd).1 (by rw [e]; simp)
  have mq : (q, 1416) ∈ own := N.mem _ (by simp)
  obtain ⟨hr, hp, hi⟩ := own_regions H N.kept Ro mq (N.mem _ (by simp)) hne (show 24 * j + 24 ≤ 1416 by omega) (show j < 167 by omega)
  have B := base_words H N.kept Ro hB
  have hv := srcAll_small (j) (by omega)
  have w0 := word_zero.mpr (word_ofNat (A.ow.all.vals (j) (by omega)))
  refine go H hpl N.kept (okBlk1 _ hv) [q, BitVec.ofNat 64 j, 167, bp + BitVec.ofNat 64 2672, BitVec.ofNat 64 (2672 - 16 * j), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, q + BitVec.ofNat 64 (24 * j), bp + BitVec.ofNat 64 (16 * (j)), addrOf basesL] 24 (lim_own _ hv).1.1 rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun p hp ↦ ⟨_, mq, hi p hp⟩⟩) N.reach
    ⟨A.rax, A.rcx.trans (by exact (ptr_eval (p := q + BitVec.ofNat 64 (24 * j)) _ 1 16 rfl).symm), A.rdx, A.r9, A.r10, A.r12, A.r13, A.r14.trans (by exact ((ptr_eval (p := bp + BitVec.ofNat 64 (16 * j)) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), A.r15, A.rbp, trivial⟩
    ⟨w0, word_zero.mpr (word_zero.mp (B 0 (by omega))), B 1 (by omega), B 2 (by omega), B 3 (by omega), B 4 (by omega), B 5 (by omega), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial, trivial, trivial⟩ (lim_own _ hv).1.2 ⟨fun st1 G _ ↦ ?_, fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ ?_, trivial⟩
  · have e := congrArg BitVec.toNat ((isZ_iff G.conds.1).mp rfl)
    have e' : (BitVec.ofNat 64 (2672 - 16 * j)).toNat = 0 := e
    rw [ofNat_lt (by omega)] at e'
    omega
  all_goals
    have hq := last_iff (j := j) G.conds.1 rfl (by decide) (by omega)
    have O1 := A.ow.step H G k1 rfl (by exact Env.base_eq rfl) (by omega) (by omega) rfl (by rw [Nat.zero_add]; exact G.words) hc
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -⟩ := G.regs
    have e1 : reg st1.data .rcx = q + BitVec.ofNat 64 (24 * (j + 1)) + BitVec.ofNat 64 16 := (g2.trans (by exact ptr_eval (p := q + BitVec.ofNat 64 (24 * j)) _ 1 40 rfl)).trans (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)
    have e2 : reg st1.data .r14 = bp + BitVec.ofNat 64 (16 * (j + 1)) := (g9.trans (by exact ptr_eval (p := bp + BitVec.ofNat 64 (16 * j)) _ 2 16 rfl)).trans (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)
    have e3 : reg st1.data .rbp = BitVec.ofNat 64 (2672 - 16 * (j + 1)) := by
      refine g4.trans ((bv_add64 _ _).trans ?_)
      show BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 (2672 - 16 * j) = _
      rw [show 2672 - 16 * j = 16 + (2672 - 16 * (j + 1)) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact BitVec.zero_add _
  · exact next st1 ⟨O1, g1, e1, g3.trans (succ_eval rfl), g5, g6, g7, g8, e2, g10, e3⟩ (by rw [ite_eq_left (hq.mp rfl)]; exact G.pc)
  · exact next st1 ⟨O1, g1, e1, g3.trans (succ_eval rfl), g5, g6, g7, g8, e2, g10, e3⟩ (by rw [ite_eq_right (fun h ↦ Bool.false_ne_true (hq.mpr h))]; exact G.pc)

set_option maxHeartbeats 1600000 in
/-- **A turn of the loop over the sources of the pull side, or of the count side.** -/
theorem own_side (hpl : Placed peCode k) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {s : Nat} (hs : s = 1 ∨ s = 2) {bp q : BitVec 64} {j : Nat} (hj : j < sideN s) (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true) (A : AtS s dx Xs bp q σ' own ws j st) (hpc : st.pc = Host.addrOf (k + sideI s))
    (next : ∀ st', AtS s dx Xs bp q σ' own ws (j + 1) st' → st'.pc = Host.addrOf (k + if j + 1 = sideN s then sideE s else sideI s) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := side_facts hs
  have N := A.ow.now
  have hne : (q, 24 * sideN s) ≠ (bp, 2672) := fun e ↦ (List.nodup_cons.mp N.nd).1 (by rw [e]; simp)
  have mq : (q, 24 * sideN s) ∈ own := N.mem _ (by simp)
  obtain ⟨hr, hp, hi⟩ := own_regions H N.kept Ro mq (N.mem _ (by simp)) hne (show 24 * j + 24 ≤ 24 * sideN s by omega) (show sideO s + j < 167 by omega)
  have B := base_words H N.kept Ro hB
  have hv := srcAll_small (sideO s + j) (by omega)
  have w0 := word_zero.mpr (word_ofNat (A.ow.all.vals (sideO s + j) (by omega)))
  obtain ⟨cs, hw⟩ := okBlk hs hv
  have hl := (lim_own _ hv).2 s s4 s5
  refine go H hpl N.kept hw [q, BitVec.ofNat 64 j, BitVec.ofNat 64 (sideN s), bp + BitVec.ofNat 64 2672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, q + BitVec.ofNat 64 (24 * j), bp + BitVec.ofNat 64 (16 * (sideO s + j)), addrOf basesL] 24 hl.1 rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun p hp ↦ ⟨_, mq, hi p hp⟩⟩) N.reach
    ⟨A.rax, A.rdx.trans (by exact (ptr_eval (p := q + BitVec.ofNat 64 (24 * j)) _ 1 16 rfl).symm), A.rcx, A.rbp, A.r12, A.r13, A.r14.trans (by exact ((ptr_eval (p := bp + BitVec.ofNat 64 (16 * (sideO s + j))) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), A.r15, trivial⟩
    ⟨w0, word_zero.mpr (word_zero.mp (B 0 (by omega))), B 1 (by omega), B 2 (by omega), B 3 (by omega), B 4 (by omega), B 5 (by omega), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hl.2 ⟨fun st1 G _ ↦ ?_, fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ ?_, trivial⟩
  · have e := ((ptr_eval (p := bp + BitVec.ofNat 64 (16 * (sideO s + j))) _ 2 0 rfl).trans (BitVec.add_zero _)).symm.trans ((isE_iff G.conds.1).mp rfl)
    have := off_inj (by omega) (by omega) e
    omega
  all_goals
    have hq := last_iff (n := sideN s) (j := j) G.conds.1 rfl (show sideN s < 2 ^ 64 by omega) (by omega)
    have O1 := A.ow.step H G k1 rfl (by exact Env.base_eq rfl) (by omega) (by omega) rfl G.words hc
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := G.regs
    have e1 : reg st1.data .rdx = q + BitVec.ofNat 64 (24 * (j + 1)) + BitVec.ofNat 64 16 := (g3.trans (by exact ptr_eval (p := q + BitVec.ofNat 64 (24 * j)) _ 1 40 rfl)).trans (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)
    have e2 : reg st1.data .r14 = bp + BitVec.ofNat 64 (16 * (sideO s + (j + 1))) := (g7.trans (by exact ptr_eval (p := bp + BitVec.ofNat 64 (16 * (sideO s + j))) _ 2 16 rfl)).trans (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2)
  · exact next st1 ⟨O1, g1, e1, g2.trans (succ_eval rfl), g4, g5, g6, e2, g8⟩ (by rw [ite_eq_left (hq.mp rfl)]; exact G.pc)
  · exact next st1 ⟨O1, g1, e1, g2.trans (succ_eval rfl), g4, g5, g6, e2, g8⟩ (by rw [ite_eq_right (fun h ↦ Bool.false_ne_true (hq.mpr h))]; exact G.pc)

theorem push_from (hpl : Placed peCode k) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {bp q : BitVec 64} (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true)
    (cont : ∀ st', AtP dx Xs bp q σ' own ws 59 st' → st'.pc = Host.addrOf (k + 4417) → Eventually (step1 Host.exe) R st') : ∀ n j st, n + j + 1 = 59 → AtP dx Xs bp q σ' own ws j st → st.pc = Host.addrOf (k + 4401) → Eventually (step1 Host.exe) R st
  | 0, j, st, hj, A, hpc => own_push H hpl Ro hB (by omega) hc A hpc fun st' A' p' ↦ by
    have e : j + 1 = 59 := by omega
    rw [ite_eq_left e] at p'
    exact cont st' (e ▸ A') p'
  | n + 1, j, st, hj, A, hpc => own_push H hpl Ro hB (by omega) hc A hpc fun st' A' p' ↦ by
    rw [ite_eq_right (by omega)] at p'
    exact push_from hpl Ro hB hc cont n (j + 1) st' (by omega) A' p'

theorem side_from (hpl : Placed peCode k) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {s : Nat} (hs : s = 1 ∨ s = 2) {bp q : BitVec 64} (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true)
    (cont : ∀ st', AtS s dx Xs bp q σ' own ws (sideN s) st' → st'.pc = Host.addrOf (k + sideE s) → Eventually (step1 Host.exe) R st') : ∀ n j st, n + j + 1 = sideN s → AtS s dx Xs bp q σ' own ws j st → st.pc = Host.addrOf (k + sideI s) → Eventually (step1 Host.exe) R st
  | 0, j, st, hj, A, hpc => own_side H hpl Ro hB hs (by omega) hc A hpc fun st' A' p' ↦ by
    have e : j + 1 = sideN s := by omega
    rw [ite_eq_left e] at p'
    exact cont st' (e ▸ A') p'
  | n + 1, j, st, hj, A, hpc => own_side H hpl Ro hB hs (by omega) hc A hpc fun st' A' p' ↦ by
    rw [ite_eq_right (by omega)] at p'
    exact side_from hpl Ro hB hs hc cont n (j + 1) st' (by omega) A' p'

end

#guard_axioms push_from
#guard_axioms side_from

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
