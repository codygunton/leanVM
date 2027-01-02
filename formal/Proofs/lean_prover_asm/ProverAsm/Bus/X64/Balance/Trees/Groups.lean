module

public import ProverAsm.Bus.X64.Balance.Trees.Frees
import all ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import ProverAsm.Bus.X64.Balance.Trees.First
import ProverAsm.Bus.X64.Balance.Trees.More
import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
import ProverAsm.Heavy

/-!
# The loops of the frees behind the trees (x86-64)

`terms_run`: all terms of a `Vec<LeafBlock>` are freed. `groups_run`: from the head of a group (3389) all groups' blocks are freed (3416).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- Three times a value, as the walk writes it. -/
def x3 : Sym := .bin .add .W64 (va 0) (.bin .mul .W64 (va 0) (.lit 2))

def cNil3 : SBool := .cmp .eq .W64 (.bin .and .W64 (va 3) (va 3)) (.lit 0)
def cLastG : SBool := .cmp .eq .W64 (.bin .add .W64 (va 0) (.lit 1)) (va 1)

/-- The walks of a group. -/
def WG : Prop :=
  (∃ S0 S1, run code jtF [3402, 3408] f2.i f2.S = some [⟨[(cNil3, true)], S0, .at 3408⟩, ⟨[(cNil3, false)], S1, .at 3402⟩] ∧
    lfOk [24] 1 f2 8 [] [(.r12, va 0), (.r13, .reg .r13), (.rbp, x3), (.r14, va 2)] [] S0 = true ∧
    lfOk [24] 1 f2 8 [] [(.r12, va 0), (.r13, .reg .r13), (.rbp, x3), (.r14, va 2), (.r15, va 3), (.rbx, .bin .add .W64 (va 2) (.lit 8))] [] S1 = true) ∧
  FreeW 3408 [24] [(.rbp, x3), (.r14, va 1), (.r13, .label "free")] [fw 16 (va 2), ⟨1, 0, 8, va 3⟩] 3385 3415 3 1 [(.r12, .reg .r12), (.r13, .label "free")] (alG 2) ∧
  HopW 3415 [] 3385 (sameR [.r12, .r13]) ∧
  ∃ S0 S1, run code jtF [3389, 3416] f6.i f6.S = some [⟨[(cLastG, true)], S0, .at 3416⟩, ⟨[(cLastG, false)], S1, .at 3389⟩] ∧ lfOk [] 0 f6 8 [] [] [] S0 = true ∧ lfOk [] 0 f6 8 [] [(.r12, .bin .add .W64 (va 0) (.lit 1)), (.r13, .reg .r13)] [] S1 = true

/-- The blocks of the groups from `g` on, of `m`: of each its buffer and its blocks' terms. -/
def groupsFrom (G : Grp) (len : Nat → Nat) (g m : Nat) : List (BitVec 64 × Nat) := (List.range' g (m - g)).flatMap fun i ↦ lbBlocks (G.bufs i) (G.terms i) (len i)

/-- What the loop over the groups reads: the buffer's address and the number of the groups, and of each group its `Vec` and its blocks. -/
structure GroupsIn (c : Call) (G : Grp) (len : Nat → Nat) (n : Nat) (m : MachineData) : Prop where
  buf : FW c m 16 G.buf.1.toNat
  num : FW c m 64 n
  fit : n ≤ G.buf.2
  each : ∀ g < n, UsizeAt m.dmem (off G.buf.1 (24 * g)) (G.bufs g).2 ∧ UsizeAt m.dmem (off G.buf.1 (24 * g + 8)) (G.bufs g).1.toNat ∧ UsizeAt m.dmem (off G.buf.1 (24 * g + 16)) (len g)
  terms : ∀ g < n, TermsIn m.dmem ((G.bufs g).1, 88 * (G.bufs g).2) (G.terms g) (len g)

/-- **The head of group `g`** (3389). -/
structure AtGroup [Host] (k : Nat) (c : Call) (lines : Nat → BitVec 64 × Nat) (G : Grp) (len : Nat → Nat) (n : Nat) (R : List (BitVec 64 × Nat)) (m1 : MachineData) (g : Nat) (st : MachineState) : Prop where
  left : Left c lines (groupsFrom G len g n ++ R) m1 st.data
  pc : st.pc = Host.addrOf (k + 3389)
  r12 : reg st.data .r12 = N g
  r13 : reg st.data .r13 = freeA

end

public section

theorem wg_ok : WG := ⟨⟨_, _, h2, by decide +kernel, by decide +kernel⟩, ⟨_, _, h5, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩, ⟨_, h5r, by decide +kernel⟩, ⟨_, _, h6, by decide +kernel, by decide +kernel⟩⟩

theorem groupsFrom_cons {G : Grp} {len : Nat → Nat} {g n : Nat} (h : g < n) : groupsFrom G len g n = lbBlocks (G.bufs g) (G.terms g) (len g) ++ groupsFrom G len (g + 1) n := by
  unfold groupsFrom
  rw [show n - g = (n - (g + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem groupsFrom_end {G : Grp} {len : Nat → Nat} {g n : Nat} (h : n ≤ g) : groupsFrom G len g n = [] := by unfold groupsFrom; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem mul_N (a b : Nat) : BinOp.apply .mul .W64 (N a) (BitVec.ofNat 64 b) = N (a * b) := by simp only [BinOp.apply, ext_W64, low_W64, BitVec.ofNat_mul]

theorem sub_one {a : Nat} (h : 1 ≤ a) : BinOp.apply .sub .W64 (N a) (BitVec.ofNat 64 1) = N (a - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.ofNat_add, Nat.add_sub_cancel]
  exact BitVec.add_sub_cancel _ _

theorem x3_N (a : Nat) : BinOp.apply .add .W64 (N a) (BinOp.apply .mul .W64 (N a) (BitVec.ofNat 64 2)) = N (3 * a) := by
  rw [mul_N, add_N]
  exact congrArg N (by omega)

theorem mul8_N (a : Nat) : BinOp.apply .mul .W64 (N a) (BitVec.ofNat 64 8) = N (8 * a) := (mul_N a 8).trans (congrArg N (Nat.mul_comm a 8))

theorem shl3_N (a : Nat) : BinOp.apply .shl .W64 (N a) (BitVec.ofNat 64 3) = N (8 * a) := by
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own own' R : List (BitVec 64 × Nat)} {s0 st : MachineState} {m1 m2 m : MachineData} {k Sr : Nat} (hfree : FreeSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hp : Placed code k) (hE : AtEntry c)
include hfree hSr hp hE

/-- **The terms of a block are freed.** -/
theorem term_step {L : TL} (hL : L.Ok) {b : BitVec 64 × Nat} {terms : Nat → BitVec 64 × Nat} {n j : Nat} {kv : Reg64 → BitVec 64} (hb : b ∈ R) (hT : TermsIn m1.dmem b terms n) (hn : n < 2 ^ 63) (hj : j < n) (h : AtTerm L k c lines b terms n R m1 kv j st)
    (hr : Reaches s0 st) : Eventually (step1 Host.exe) (fun st' ↦ ((j + 1 < n ∧ AtTerm L k c lines b terms n R m1 kv (j + 1) st') ∨
      (j + 1 = n ∧ st'.pc = Host.addrOf (k + L.e) ∧ Left c lines R m1 st'.data ∧ reg st'.data L.Q = freeA ∧ ∀ r ∈ L.K, reg st'.data r = kv r)) ∧ Reaches s0 st') st := by
  obtain ⟨hl, hpc, r1, r2, r3, r4⟩ := h
  obtain ⟨w1, w2, S0, S1, hw, n0, n1⟩ := hL
  rw [termsFrom_cons hj, List.append_assoc] at hl
  have hb' : b ∈ vb 48 (terms j) ++ (termsFrom terms (j + 1) n ++ R) := List.mem_append_right _ (List.mem_append_right _ hb)
  obtain ⟨hfit, hT⟩ := hT
  obtain ⟨u1, u2⟩ := hT j hj
  have v1 := hl.usize hb' (o := 88 * j) (by omega) u1
  have v2 := hl.usize hb' (o := 88 * j + 8) (by omega) u2
  have hop' : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.t) ∧ Left c lines (termsFrom terms (j + 1) n ++ R) m1 st'.data ∧ reg st'.data L.P = off b.1 (88 * j + 8) ∧ reg st'.data L.Q = freeA ∧ reg st'.data L.N = N (n - j) ∧
      (∀ r ∈ L.K, reg st'.data r = kv r) ∧ Reaches s0 st') st := by
    refine (free_if hfree hSr hp hE w1 [(off b.1 (88 * j), 16)] [N (terms j).2, (terms j).1] hl hpc rfl (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨b, hb', 88 * j, rfl, show 88 * j + 16 ≤ b.2 by omega, show 0 < 16 by decide⟩) (List.pairwise_singleton _ _)
      (fun p hp' ↦ ?_) (fun x hx ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) rfl u1.1 rfl hr).bind fun st1 ⟨q1, q2, q3, q4⟩ ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact r1.trans (off_off b.1 (88 * j) 8).symm
      · exact r2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨rfl, ?_⟩
        show WordAt _ (off (off b.1 (88 * j)) 0) 8 (N _).toNat
        rw [off_off, ofNat_nat u1.1]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt v1
      · refine ⟨rfl, ?_⟩
        show WordAt _ (off (off b.1 (88 * j)) 8) 8 (terms j).1.toNat
        rw [off_off]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt v2
    · obtain ⟨g1, g2, g3, g4⟩ := q3
      have g1 : reg st1.data L.P = off (off b.1 (88 * j)) 8 := g1
      rw [off_off] at g1
      have g3 := g3.trans r3
      have g4 : ∀ r ∈ L.K, reg st1.data r = kv r := fun r hr ↦ (sameR_of g4 r hr).trans (r4 r hr)
      rcases q1 with q1 | q1
      · exact .done _ ⟨q1, q2, g1, g2, g3, g4, q4⟩
      · refine (hop hp hE (by omega) w2 [] q2 q1 (fun _ h ↦ absurd h List.not_mem_nil) q4).mono fun st2 ⟨e1, e2, e3, e4⟩ ↦ ?_
        have e3 := sameR_of e3
        exact ⟨e1, e2, (e3 _ List.mem_cons_self).trans g1, (e3 _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans g2, (e3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans g3,
          fun r hr ↦ (e3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).trans (g4 r hr), e4⟩
  refine hop'.bind fun st1 ⟨e1, e2, e3, e4, e5, e6, e7⟩ ↦ ?_
  obtain ⟨σ', bd⟩ := e2.1
  have tst : ∀ {r}, CmpOp.eq.apply .W64 (BinOp.apply .sub .W64 (N (n - j)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = r → r = decide (j + 1 = n) := fun h ↦ by
    rw [sub_one (by omega)] at h
    rw [eq_dec h]
    exact decide_eq_decide.mpr ((N_inj (by omega) (by decide)).trans (by omega))
  refine tm_walk hE bd (by omega) hp [] [] [off b.1 (88 * j + 8), N (n - j)] hw e1 rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩ ⟨fun st2 hl2 hr2 hk2 ↦ .done _ ⟨.inr ?_, e7.trans hr2⟩, fun st2 hl2 hr2 hk2 ↦ .done _ ⟨.inl ?_, e7.trans hr2⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact e3
    · exact e5
  · obtain ⟨K, g, -⟩ := lf_out (rw := []) (rr := []) (vs := [off b.1 (88 * j + 8), N (n - j)]) hl2 hk2 n0
    have g := sameR_of g
    have ht := of_decide_eq_true (tst hl2.2.1.1).symm
    have hs := e2.walk hE bd K rfl rfl
    have hb2 := K.body
    rw [termsFrom_end (by omega), List.nil_append] at hs hb2
    exact ⟨ht, hl2.2.2, ⟨⟨σ', hb2⟩, hs⟩, (g _ List.mem_cons_self).trans e4, fun r hr ↦ (g r (List.mem_cons_of_mem _ hr)).trans (e6 r hr)⟩
  · obtain ⟨K, ⟨g1, g2, g⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := [off b.1 (88 * j + 8), N (n - j)]) hl2 hk2 n1
    have g := sameR_of g
    have ht := of_decide_eq_false (tst hl2.2.1.1).symm
    refine ⟨by omega, ⟨⟨σ', K.body⟩, e2.walk hE bd K rfl rfl⟩, hl2.2.2, g1.trans ?_, (g _ List.mem_cons_self).trans e4, (g2.trans (sub_one (by omega))).trans (congrArg N (by omega)), fun r hr ↦ (g r (List.mem_cons_of_mem _ hr)).trans (e6 r hr)⟩
    show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (off b.1 (88 * j + 8)) = off b.1 (88 * (j + 1) + 8)
    rw [show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (off b.1 (88 * j + 8)) = off (off b.1 (88 * j + 8)) 88 by simp only [BinOp.apply, ext_W64, low_W64]; exact BitVec.add_comm _ _, off_off]
    exact congrArg (off b.1) (by omega)

/-- **All terms of a `Vec<LeafBlock>` are freed.** -/
theorem terms_run {L : TL} (hL : L.Ok) {b : BitVec 64 × Nat} {terms : Nat → BitVec 64 × Nat} {n : Nat} {kv : Reg64 → BitVec 64} (hb : b ∈ R) (hT : TermsIn m1.dmem b terms n) (hn : n < 2 ^ 63) :
    ∀ (d j : Nat) (st : MachineState), n - j ≤ d → j < n → AtTerm L k c lines b terms n R m1 kv j st → Reaches s0 st →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.e) ∧ Left c lines R m1 st'.data ∧ reg st'.data L.Q = freeA ∧ (∀ r ∈ L.K, reg st'.data r = kv r) ∧ Reaches s0 st') st := by
  intro d
  induction d with
  | zero => exact fun j st hd hj _ _ ↦ absurd hj (by omega)
  | succ d ih =>
    intro j st hd hj h hr
    exact (term_step hfree hSr hp hE hL hb hT hn hj h hr).bind fun st1 ⟨h, hr⟩ ↦ h.elim (fun ⟨h1, h⟩ ↦ ih (j + 1) st1 (by omega) h1 h hr) fun ⟨_, h1, h2, h3, h4⟩ ↦ .done _ ⟨h1, h2, h3, h4, hr⟩

end

#guard_axioms terms_run

end

end ProverAsm.Bus.X64.Balance.Trees
