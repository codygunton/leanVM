module

public import ProverAsm.Bus.X64.Balance.Trees.Groups
import all ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Trees.First
import ProverAsm.Bus.X64.Balance.Trees.More
import ProverAsm.Bus.X64.Balance.Return
import ProverAsm.Heavy

/-!
# All frees behind the trees (x86-64)

`frees_run`: from 3371 the tasks, the groups, the shapes, the `LeafBlock`s and the columns are freed (3454), and the other blocks stay.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Model.Bus.Stages (BusState)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

def cNil1 : SBool := .cmp .eq .W64 (.bin .and .W64 (va 1) (va 1)) (.lit 0)

/-- The walks beside those of a group. -/
def WF : Prop :=
  FreeW 3371 [] [] [fw 848 (va 0), fw 856 (va 1)] 3375 3375 0 1 [] ∧
  (∃ S0 S1, run code jtF [3389, 3416] f1.i f1.S = some [⟨[(cNil1, true)], S0, .at 3416⟩, ⟨[(cNil1, false)], S1, .at 3389⟩] ∧ lfOk [8] 0 f1 8 [(0, 24, 32), (0, 72, 80)] [] [(16, va 0), (64, va 1)] S0 = true ∧
    lfOk [8] 0 f1 8 [(0, 24, 32), (0, 72, 80)] [(.r12, .lit 0), (.r13, .label "free")] [(16, va 0), (64, va 1)] S1 = true) ∧
  FreeW 3416 [] [] [fw 816 (va 0), fw 16 (va 1)] 3421 3421 0 1 [] ∧ FreeW 3421 [] [] [fw 640 (va 0), fw 672 (va 1)] 3426 3426 0 1 [] ∧
  (∃ S0 S1, run code jtF [3438, 3444] f9.i f9.S = some [⟨[(cNil1, true)], S0, .at 3444⟩, ⟨[(cNil1, false)], S1, .at 3438⟩] ∧ lfOk [8] 0 f9 8 [] [(.rbx, va 0)] [] S0 = true ∧
    lfOk [8] 0 f9 8 [] [(.rbx, va 0), (.r14, va 1), (.r15, .bin .add .W64 (va 0) (.lit 8)), (.r12, .label "free")] [] S1 = true) ∧
  FreeW 3444 [] [(.rbx, va 0)] [fw 648 (va 1)] 3449 3449 1 0 [] ∧ FreeW 3449 [] [] [fw 872 (va 0), fw 880 (va 1)] 3454 3454 0 1 []

/-- The number of blocks of group `g`. -/
def lenG (gs : List (List LeafBlock)) (g : Nat) : Nat := (gs.getD g []).length

end

public section

theorem wf_ok : WF := ⟨⟨_, _, h0, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩, ⟨_, _, h1, by decide +kernel, by decide +kernel⟩, ⟨_, _, h7, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩, ⟨_, _, h8, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩,
  ⟨_, _, h9, by decide +kernel, by decide +kernel⟩, ⟨_, _, i2, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩, ⟨_, _, i3, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩⟩

theorem and0 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, ext, low, Width.bits]

/-- The test of a number against `0`. -/
theorem nil_dec {n : Nat} {r : Bool} (hn : n < 2 ^ 64) (h : CmpOp.eq.apply .W64 (BinOp.apply .and .W64 (N n) (N n)) (BitVec.ofNat 64 0) = r) : r = decide (n = 0) := by
  rw [and0] at h
  rw [eq_dec h]
  exact decide_eq_decide.mpr (N_inj hn (by decide))

theorem vb_mem {sz : Nat} {b : BitVec 64 × Nat} (h : b.2 ≠ 0) : (b.1, sz * b.2) ∈ vb sz b := by unfold vb; rw [ite_eq_right h]; exact List.mem_singleton_self _

theorem termsIn_of {d : DataMem} {p : BitVec 64} {buf : BitVec 64 × Nat} {terms : Nat → BitVec 64 × Nat} {bs : List LeafBlock} (h : LeafBlocksAt d p buf terms bs) : TermsIn d (buf.1, 88 * buf.2) terms bs.length :=
  ⟨Nat.mul_le_mul_left _ h.1.le, fun j hj ↦ ⟨(h.2.2 j hj).2.1, by
    obtain ⟨⟨⟨_, -, u, -⟩, -⟩, -⟩ := (h.2.2 j hj).1
    rwa [off_off] at u⟩⟩

theorem perm3 {α : Type} (A B C : List α) : (B ++ (A ++ C)).Perm (A ++ B ++ C) := by
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right C

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own own' R K : List (BitVec 64 × Nat)} {s0 st : MachineState} {m1 m2 m : MachineData} {k Sr : Nat} {s : BusState} {B : Blk} {G : Grp} {ts : BitVec 64 × Nat}

/-- A frame's word as a walk reads it. -/
theorem fw_val {E : Env} {o v : Nat} {x : Sym} (hb : E.base 0 = rspOf c.m0 - BitVec.ofNat 64 2464) (h : FW c m o v) (e : (x.eval E).toNat = v) : (fw o x).n = 8 ∧ WordAt m.dmem (E.base (fw o x).r + BitVec.ofNat 64 (fw o x).off) 8 ((fw o x).v.eval E).toNat :=
  ⟨rfl, by
    show WordAt m.dmem (E.base 0 + BitVec.ofNat 64 (o + 8)) 8 (x.eval E).toNat
    rw [hb]
    exact fw_in h e⟩

variable (hfree : FreeSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hp : Placed code k) (hE : AtEntry c)
include hfree hSr hp hE

/-- **A group is freed.** -/
theorem group_step {len : Nat → Nat} {n g : Nat} (hb : (G.buf.1, 24 * G.buf.2) ∈ R) (hG : GroupsIn c G len n m1) (hg : g < n) (hn : n < 2 ^ 62) (h : AtGroup k c lines G len n R m1 g st) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ((g + 1 < n ∧ AtGroup k c lines G len n R m1 (g + 1) st') ∨ (g + 1 = n ∧ st'.pc = Host.addrOf (k + 3416) ∧ Left c lines R m1 st'.data)) ∧ Reaches s0 st') st := by
  obtain ⟨hl, hpc, r1, r2⟩ := h
  obtain ⟨⟨S0, S1, hw, n0, n1⟩, wf5, whop, ⟨S2, S3, hw6, n2, n3⟩⟩ := wg_ok
  have hS : 2464 ≤ c.S := by omega
  obtain ⟨u1, u2, u3⟩ := hG.each g hg
  have hT := hG.terms g hg
  have hfit := hG.fit
  let rest := groupsFrom G len (g + 1) n ++ R
  have hl : Left c lines (termsFrom (G.terms g) 0 (len g) ++ (vb 88 (G.bufs g) ++ rest)) m1 st.data := by
    refine hl.perm ?_
    rw [groupsFrom_cons hg, lbBlocks, ← termsFrom_all, List.append_assoc (vb 88 (G.bufs g) ++ _)]
    exact perm3 _ _ _
  have hb1 : (G.buf.1, 24 * G.buf.2) ∈ vb 88 (G.bufs g) ++ rest := List.mem_append_right _ (List.mem_append_right _ hb)
  have hb0 := List.mem_append_right (termsFrom (G.terms g) 0 (len g)) hb1
  obtain ⟨σ', bd⟩ := hl.1
  let rw' : List (BitVec 64 × Nat) := [(off G.buf.1 (24 * g), 24)]
  have al : ∀ {z : BitVec 64}, z = BinOp.apply .add .W64 G.buf.1 (N (8 * (3 * g))) → z = off G.buf.1 (24 * g) + BitVec.ofInt 64 0 := fun h ↦ by
    rw [h, add_zero0, add_off]
    exact congrArg (off G.buf.1) (by omega)
  have key : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3408) ∧ Left c lines (vb 88 (G.bufs g) ++ rest) m1 st'.data ∧ reg st'.data .r13 = freeA ∧ reg st'.data .r12 = N g ∧ reg st'.data .rbp = N (3 * g) ∧ reg st'.data .r14 = (G.bufs g).1 ∧ Reaches s0 st') st := by
    let vs : List (BitVec 64) := [N g, G.buf.1, (G.bufs g).1, N (len g)]
    refine tm_walkG hE bd hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hb0, 24 * g, rfl, show 24 * g + 24 ≤ 24 * G.buf.2 by omega, show 0 < 24 by decide⟩) (List.pairwise_singleton _ _)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩
      ⟨fun st1 hl1 hr1 hk1 ↦ ?_, fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
    · obtain rfl := List.mem_singleton.mp hy
      exact r1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact fw_val rfl (hl.fw hG.buf (by omega)) rfl
      · refine ⟨rfl, ?_⟩
        show WordAt _ (off (off G.buf.1 (24 * g)) 8) 8 _
        rw [off_off]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt (hl.usize (b := (G.buf.1, 24 * G.buf.2)) hb0 (by show 24 * g + 8 + 8 ≤ 24 * G.buf.2; omega) u2)
      · refine ⟨rfl, ?_⟩
        show WordAt _ (off (off G.buf.1 (24 * g)) 16) 8 (N (len g)).toNat
        rw [off_off, ofNat_nat u3.1]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt (hl.usize (b := (G.buf.1, 24 * G.buf.2)) hb0 (by show 24 * g + 16 + 8 ≤ 24 * G.buf.2; omega) u3)
    · simp only [alG, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact al (congrArg (BinOp.apply .add .W64 G.buf.1) ((congrArg (fun z ↦ BinOp.apply .shl .W64 z (BitVec.ofNat 64 3)) (x3_N g)).trans (shl3_N _)))
      · exact al (congrArg (BinOp.apply .add .W64 G.buf.1) ((congrArg (fun z ↦ BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (x3_N g)).trans (mul8_N _)))
    · obtain ⟨K, ⟨g1, g2, g3, g4, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n0
      have e := of_decide_eq_true (nil_dec u3.1 hl1.2.1.1).symm
      have hs := hl.walk hE bd K rfl rfl
      have hb2 := K.body
      rw [termsFrom_end (by omega), List.nil_append] at hs hb2
      exact .done _ ⟨hl1.2.2, ⟨⟨σ', hb2⟩, hs⟩, g2.trans r2, g1, g3.trans (x3_N g), g4, hr.trans hr1⟩
    · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
      have e := of_decide_eq_false (nil_dec u3.1 hl1.2.1.1).symm
      have hT1 : 88 * len g ≤ 88 * (G.bufs g).2 := hT.1
      have hm : ((G.bufs g).1, 88 * (G.bufs g).2) ∈ vb 88 (G.bufs g) ++ rest := List.mem_append_left _ (vb_mem (by omega))
      have hlt := (own_live bd.call (List.mem_append_right (termsFrom (G.terms g) 0 (len g)) hm)).2.2.2.1
      simp only at hlt
      let kv : Reg64 → BitVec 64 := fun r ↦ if r = .r12 then N g else if r = .rbp then N (3 * g) else (G.bufs g).1
      refine (terms_run hfree hSr hp hE l1_ok (kv := kv) hm hT (by omega) _ 0 st1 (Nat.le_refl _) (by omega) ⟨⟨⟨σ', K.body⟩, hl.walk hE bd K rfl rfl⟩, hl1.2.2, g6.trans (add_off _ _), g2.trans r2, g5, fun r hr ↦ ?_⟩ (hr.trans hr1)).mono
        fun st2 ⟨q1, q2, q3, q4, q5⟩ ↦ ⟨q1, q2, q3, q4 .r12 (by simp [L1]), q4 .rbp (by simp [L1]), q4 .r14 (by simp [L1]), q5⟩
      simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact g1
      · exact g3.trans (x3_N g)
      · exact g4
  refine key.bind fun st1 ⟨q1, q2, q3, q4, q5, q6, q7⟩ ↦ ?_
  have key2 : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3385) ∧ Left c lines rest m1 st'.data ∧ reg st'.data .r12 = N g ∧ reg st'.data .r13 = freeA ∧ Reaches s0 st') st1 := by
    refine (free_if hfree hSr hp hE wf5 rw' [N g, (G.bufs g).1, G.buf.1, N (G.bufs g).2] q2 q1 rfl (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hb1, 24 * g, rfl, show 24 * g + 24 ≤ 24 * G.buf.2 by omega, show 0 < 24 by decide⟩) (List.pairwise_singleton _ _)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_) rfl u1.1 rfl q7).bind fun st2 ⟨t1, t2, ⟨t3, t4, _⟩, t5⟩ ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact q5.trans (x3_N g).symm
      · exact q6
      · exact q3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fw_val rfl (q2.fw hG.buf (by omega)) rfl
      · refine ⟨rfl, ?_⟩
        show WordAt _ (off (off G.buf.1 (24 * g)) 0) 8 (N _).toNat
        rw [off_off, ofNat_nat u1.1]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt (q2.usize (b := (G.buf.1, 24 * G.buf.2)) hb1 (by show 24 * g + 0 + 8 ≤ 24 * G.buf.2; omega) u1)
    · simp only [alG, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact al (congrArg (BinOp.apply .add .W64 G.buf.1) ((congrArg (fun z ↦ BinOp.apply .shl .W64 z (BitVec.ofNat 64 3)) (x3_N g)).trans (shl3_N _)))
      · exact al (congrArg (BinOp.apply .add .W64 G.buf.1) ((congrArg (fun z ↦ BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (x3_N g)).trans (mul8_N _)))
    · rcases t1 with t1 | t1
      · exact .done _ ⟨t1, t2, t3.trans q4, t4, t5⟩
      · refine (hop hp hE hS whop [] t2 t1 (fun _ h ↦ absurd h List.not_mem_nil) t5).mono fun st3 ⟨e1, e2, e3, e4⟩ ↦ ?_
        have e3 := sameR_of e3
        exact ⟨e1, e2, (e3 .r12 (by simp)).trans (t3.trans q4), (e3 .r13 (by simp)).trans t4, e4⟩
  refine key2.bind fun st2 ⟨t1, t2, t3, t4, t5⟩ ↦ ?_
  obtain ⟨σ2, bd2⟩ := t2.1
  let vs : List (BitVec 64) := [N g, N n]
  have tst : ∀ {r}, CmpOp.eq.apply .W64 (BinOp.apply .add .W64 (N g) (BitVec.ofNat 64 1)) (N n) = r → r = decide (g + 1 = n) := fun h ↦ by
    rw [add_N] at h
    rw [eq_dec h]
    exact decide_eq_decide.mpr (N_inj (by omega) (by omega))
  refine tm_walk hE bd2 hS hp [] [] vs hw6 t1 rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; exact t3)
    (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact fw_val rfl (t2.fw hG.num (by omega)) (ofNat_nat (by omega))) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st3 hl3 hr3 hk3 ↦ .done _ ⟨.inr ?_, t5.trans hr3⟩, fun st3 hl3 hr3 hk3 ↦ .done _ ⟨.inl ?_, t5.trans hr3⟩, trivial⟩
  · obtain ⟨K, -, -⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl3 hk3 n2
    have e := of_decide_eq_true (tst hl3.2.1.1).symm
    have hs := t2.walk hE bd2 K rfl rfl
    have hb2 := K.body
    simp only [rest, groupsFrom_end (show n ≤ g + 1 by omega), List.nil_append] at hs hb2
    exact ⟨e, hl3.2.2, ⟨σ2, hb2⟩, hs⟩
  · obtain ⟨K, ⟨g1, g2, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl3 hk3 n3
    have e := of_decide_eq_false (tst hl3.2.1.1).symm
    exact ⟨by omega, ⟨⟨σ2, K.body⟩, t2.walk hE bd2 K rfl rfl⟩, hl3.2.2, g1.trans (add_N _ _), g2.trans t4⟩

/-- **All groups are freed.** -/
theorem groups_run {len : Nat → Nat} {n : Nat} (hb : (G.buf.1, 24 * G.buf.2) ∈ R) (hG : GroupsIn c G len n m1) (hn : n < 2 ^ 62) : ∀ (d g : Nat) (st : MachineState), n - g ≤ d → g < n → AtGroup k c lines G len n R m1 g st → Reaches s0 st →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3416) ∧ Left c lines R m1 st'.data ∧ Reaches s0 st') st := by
  intro d
  induction d with
  | zero => exact fun g st hd hg _ _ ↦ absurd hg (by omega)
  | succ d ih =>
    intro g st hd hg h hr
    exact (group_step hfree hSr hp hE hb hG hg hn h hr).bind fun st1 ⟨h, hr⟩ ↦ h.elim (fun ⟨h1, h⟩ ↦ ih (g + 1) st1 (by omega) h1 h hr) fun ⟨_, h1, h2⟩ ↦ .done _ ⟨h1, h2, hr⟩

/-- **From the tasks to the columns**: all that only `build_leaves` holds is freed. -/
theorem frees_run {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {xs : List (Nat × Nat × Nat)} (hB : BlocksOk c s B st.data) (hG : GroupsOk c G shs gs st.data) (hT : TasksOk c ts xs st.data) (hpc : st.pc = Host.addrOf (k + 3371))
    (b0 : Body c σ' lines (vb 24 ts ++ (groupsFrom G (lenG gs) 0 gs.length ++ (vb 24 G.buf ++ (vb 16 G.shapes ++ (termsFrom B.terms 0 (lbsOf c.a s).length ++ (vb 88 B.buf ++ (vb 16 (B.cols, c.a.cols.length + 16) ++ K))))))) 0 st.data) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3454) ∧ (∃ σ'', Body c σ'' lines K 0 st'.data) ∧ Stay c [(16, 24), (64, 72)] (psRegion c :: K) st.data st'.data ∧ Reaches s0 st') st := by
  have hS : 2464 ≤ c.S := by omega
  obtain ⟨w0, ⟨S0, S1, hw1, n0, n1⟩, w7, w8, ⟨S2, S3, hw9, n2, n3⟩, x2, x3⟩ := wf_ok
  obtain ⟨t1, t2, -⟩ := hT.1.words
  rw [bf_off] at t2
  have lt : ∀ {d : DataMem} {a : BitVec 64} {v : Nat}, WordAt d a 8 v → v < 2 ^ 64 := fun h ↦ h.2 ▸ wordOf_lt_pow _ _ 8
  let R6 := vb 16 (B.cols, c.a.cols.length + 16) ++ K
  let R5 := vb 88 B.buf ++ R6
  let R4 := termsFrom B.terms 0 (lbsOf c.a s).length ++ R5
  let R3 := vb 16 G.shapes ++ R4
  let R2 := vb 24 G.buf ++ R3
  let R1 := groupsFrom G (lenG gs) 0 gs.length ++ R2
  have b0 : Body c σ' lines (vb 24 ts ++ R1) 0 st.data := b0
  have refl : ∀ {own : List (BitVec 64 × Nat)} {m : MachineData}, Stay c [] (psRegion c :: own) m m := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  -- The tasks.
  refine (free_if (ns := []) hfree hSr hp hE w0 [] [N ts.2, ts.1] ⟨⟨_, b0⟩, refl⟩ hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl (lt t1) rfl hr).bind fun st1 ⟨p1, h1, _, r1⟩ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact fw_val rfl t1 (ofNat_nat (lt t1))
    · exact fw_val rfl t2 rfl
  have p1 := p1.elim id id
  obtain ⟨σ1, b1⟩ := h1.1
  have gW : ∀ {x}, x ∈ G.blocks gs → x ∈ R1 := fun {x} hx ↦ by
    unfold Grp.blocks at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
      · exact List.mem_append_right _ (List.mem_append_left _ hx)
    · refine List.mem_append_left _ ?_
      unfold groupsFrom
      rw [Nat.sub_zero, ← List.range_eq_range']
      exact hx
  have bW : ∀ {x}, x ∈ B.blocks c.a s → x ∈ R1 := fun {x} hx ↦ by
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
    unfold Blk.blocks lbBlocks at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (List.mem_append_left _ hx)
      · exact List.mem_append_left _ (by rw [termsFrom_all]; exact hx)
  have hG1 := groupsOk_keep hG h1.2 rfl fun x hx ↦ List.mem_cons_of_mem _ (gW hx)
  have hB1 := blocksOk_keep hE b0 b1 hB h1.2 rfl fun x hx ↦ List.mem_cons_of_mem _ (bW hx)
  obtain ⟨-, a2, a3⟩ := hG1.groups.1.words
  rw [bf_off] at a2 a3
  have hg62 : gs.length < 2 ^ 62 := by
    have h1 := hG1.groups.1.le
    by_cases h0 : G.buf.2 = 0
    · omega
    · have := (own_live b1.call (gW (x := (G.buf.1, 24 * G.buf.2)) (List.mem_append_left _ (List.mem_append_right _ (vb_mem h0))))).2.2.2.1
      simp only at this
      omega
  -- The groups.
  have key : Eventually (step1 Host.exe) (fun st' ↦ ∃ m1, st'.pc = Host.addrOf (k + 3416) ∧ Left c lines R2 m1 st'.data ∧ Stay c [(16, 24), (64, 72)] (psRegion c :: R1) st1.data m1 ∧ (∃ σ2, Body c σ2 lines R1 0 m1) ∧ FW c m1 16 G.buf.1.toNat ∧ Reaches s0 st') st1 := by
    let vs : List (BitVec 64) := [G.buf.1, N gs.length]
    let rr : List (BitVec 64 × Nat) := [(gotAddr "free", 8)]
    have mk : ∀ {st2 : MachineState}, Kp c σ1 lines R1 [] [(0, 24, 32), (0, 72, 80)] 0 st1.data st2.data → Stay c [(16, 24), (64, 72)] (psRegion c :: R1) st1.data st2.data := fun K ↦ K.stay0 hE b1 (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    refine tm_walkG hE b1 hS hp [] rr vs hw1 p1 rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun r hr ↦ .inr ⟨"free", by decide +kernel, List.mem_singleton.mp hr⟩) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_)
      (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st2 hl2 hr2 hk2 ↦ ?_, fun st2 hl2 hr2 hk2 ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨rfl, got_word b1⟩
      · exact fw_val rfl a2 rfl
      · exact fw_val rfl a3 (ofNat_nat (by omega))
    · obtain ⟨K, -, ⟨u1, -⟩⟩ := lf_out (rw := []) (rr := rr) (vs := vs) hl2 hk2 n0
      have e := of_decide_eq_true (nil_dec (by omega) hl2.2.1.1).symm
      have hb2 : Body c σ1 lines R2 0 st2.data := by
        have := K.body
        simp only [R1, e, groupsFrom_end (Nat.le_refl 0), List.nil_append] at this
        exact this
      exact .done _ ⟨st2.data, hl2.2.2, ⟨⟨_, hb2⟩, refl⟩, mk K, ⟨_, K.body⟩, u1, r1.trans hr2⟩
    · obtain ⟨K, ⟨g1, g2, -⟩, ⟨u1, u2, -⟩⟩ := lf_out (rw := []) (rr := rr) (vs := vs) hl2 hk2 n1
      have e := of_decide_eq_false (nil_dec (by omega) hl2.2.1.1).symm
      have hst := mk K
      have hG2 := groupsOk_keep hG1 hst rfl fun x hx ↦ List.mem_cons_of_mem _ (gW hx)
      have hle := hG2.groups.1.le
      have hlen : ∀ g (hg : g < gs.length), lenG gs g = gs[g].length := fun g hg ↦ by unfold lenG; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
      have hIn : GroupsIn c G (lenG gs) gs.length st2.data := by
        refine ⟨u1, ofNat_nat (show gs.length < 2 ^ 64 by omega) ▸ u2, hle, fun g hg ↦ ?_, fun g hg ↦ hlen g hg ▸ termsIn_of (hG2.each g hg)⟩
        obtain ⟨⟨⟨_, -, v2, v3, -⟩, v1⟩, -⟩ := hG2.each g hg
        rw [off_off] at v2 v3
        exact ⟨v1, v2, hlen g hg ▸ v3⟩
      exact (groups_run hfree hSr hp hE (List.mem_append_left _ (vb_mem (by omega))) hIn hg62 _ 0 st2 (Nat.le_refl _) (by omega) ⟨⟨⟨_, K.body⟩, refl⟩, hl2.2.2, g1, g2⟩ (r1.trans hr2)).mono fun st3 ⟨e1, e2, e3⟩ ↦ ⟨st2.data, e1, e2, hst, ⟨_, K.body⟩, u1, e3⟩
  refine key.bind fun st2 ⟨m1, p2, h2, s2, ⟨σm, bm⟩, u16, r2⟩ ↦ ?_
  have hG2 := groupsOk_keep hG1 s2 rfl fun x hx ↦ List.mem_cons_of_mem _ (gW hx)
  have hB2 := blocksOk_keep hE b1 bm hB1 s2 rfl fun x hx ↦ List.mem_cons_of_mem _ (bW hx)
  obtain ⟨c1, -, -⟩ := hG2.groups.1.words
  -- The groups' buffer.
  refine (free_if (ns := []) hfree hSr hp hE w7 [] [N G.buf.2, G.buf.1] h2 p2 rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl (lt c1) rfl r2).bind fun st3 ⟨p3, h3, _, r3⟩ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact fw_val rfl (h2.fw c1 (by omega)) (ofNat_nat (lt c1))
    · exact fw_val rfl (h2.fw u16 (by omega)) rfl
  -- The shapes' buffer.
  refine (free_if (ns := []) hfree hSr hp hE w8 [] [N G.shapes.2, G.shapes.1] h3 (p3.elim id id) rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl (lt hG2.shapesCap) rfl r3).bind
    fun st4 ⟨p4, h4, _, r4⟩ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact fw_val rfl (h3.fw hG2.shapesCap (by omega)) (ofNat_nat (lt hG2.shapesCap))
    · exact fw_val rfl (h3.fw hG2.shapesPtr (by omega)) rfl
  -- The `LeafBlock`s.
  obtain ⟨d1, d2, d3⟩ := hB2.blocks.1.words
  rw [bf_off] at d2 d3
  have key2 : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3444) ∧ Left c lines R5 m1 st'.data ∧ reg st'.data .rbx = B.buf.1 ∧ Reaches s0 st') st4 := by
    obtain ⟨σ4, b4⟩ := h4.1
    let vs : List (BitVec 64) := [B.buf.1, N (lbsOf c.a s).length]
    let rr : List (BitVec 64 × Nat) := [(gotAddr "free", 8)]
    refine tm_walkG hE b4 hS hp [] rr vs hw9 (p4.elim id id) rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun r hr ↦ .inr ⟨"free", by decide +kernel, List.mem_singleton.mp hr⟩) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_)
      (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st5 hl5 hr5 hk5 ↦ ?_, fun st5 hl5 hr5 hk5 ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨rfl, got_word b4⟩
      · exact fw_val rfl (h4.fw d2 (by omega)) rfl
      · exact fw_val rfl (h4.fw d3 (by omega)) (ofNat_nat (lt d3))
    · obtain ⟨K, ⟨g1, -⟩, -⟩ := lf_out (rw := []) (rr := rr) (vs := vs) hl5 hk5 n2
      have e := of_decide_eq_true (nil_dec (lt d3) hl5.2.1.1).symm
      have hs := h4.walk hE b4 K rfl rfl
      have hb5 := K.body
      simp only [R4, e, termsFrom_end (Nat.le_refl 0), List.nil_append] at hs hb5
      exact .done _ ⟨hl5.2.2, ⟨⟨_, hb5⟩, hs⟩, g1, r4.trans hr5⟩
    · obtain ⟨K, ⟨g1, g2, g3, g4, -⟩, -⟩ := lf_out (rw := []) (rr := rr) (vs := vs) hl5 hk5 n3
      have e := of_decide_eq_false (nil_dec (lt d3) hl5.2.1.1).symm
      have hle := hB2.blocks.1.le
      have hm : (B.buf.1, 88 * B.buf.2) ∈ R5 := List.mem_append_left _ (vb_mem (by omega))
      have hlt := (own_live b4.call (List.mem_append_right (termsFrom B.terms 0 (lbsOf c.a s).length) hm)).2.2.2.1
      simp only at hlt
      refine (terms_run hfree hSr hp hE l2_ok (kv := fun _ ↦ B.buf.1) hm (termsIn_of hB2.blocks) (by omega) _ 0 st5 (Nat.le_refl _) (by omega) ⟨⟨⟨_, K.body⟩, h4.walk hE b4 K rfl rfl⟩, hl5.2.2, g3.trans (add_off _ _), g4, g2, fun r hr ↦ ?_⟩ (r4.trans hr5)).mono
        fun st6 ⟨q1, q2, q3, q4, q5⟩ ↦ ⟨q1, q2, q4 .rbx (by simp [L2]), q5⟩
      obtain rfl := List.mem_singleton.mp hr
      exact g1
  refine key2.bind fun st5 ⟨p5, h5, rb, r5⟩ ↦ ?_
  refine (free_if (ns := []) hfree hSr hp hE x2 [] [B.buf.1, N B.buf.2] h5 p5 rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact rb) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl (lt d1) rfl r5).bind
    fun st6 ⟨p6, h6, _, r6⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.mp hy
    exact fw_val rfl (h5.fw d1 (by omega)) (ofNat_nat (lt d1))
  -- The columns.
  obtain ⟨e1, e2, -⟩ := hB2.cols.words
  rw [bf_off] at e2
  refine (free_if (ns := []) hfree hSr hp hE x3 [] [N (c.a.cols.length + 16), B.cols] h6 (p6.elim id id) rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl (lt e1) rfl r6).mono
    fun st7 ⟨p7, h7, _, r7⟩ ↦ ⟨p7.elim id id, h7.1, ?_, r7⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact fw_val rfl (h6.fw e1 (by omega)) (ofNat_nat (lt e1))
    · exact fw_val rfl (h6.fw e2 (by omega)) rfl
  · have kR : ∀ {x}, x ∈ psRegion c :: K → x ∈ psRegion c :: R1 := fun hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx))))))
    exact ⟨((h1.2.fr.trans s2.fr).trans h7.2.fr).mono rfl, ((h1.2.own.sub fun _ ↦ kR).trans (s2.own.sub fun _ ↦ kR)).trans h7.2.own⟩

end

#guard_axioms frees_run

end

end ProverAsm.Bus.X64.Balance.Trees
