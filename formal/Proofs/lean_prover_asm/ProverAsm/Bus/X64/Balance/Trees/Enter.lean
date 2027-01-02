module

public import ProverAsm.Bus.X64.Balance.Trees.Freed
public import ProverAsm.Bus.X64.Balance.Trees.Sides
import all ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Trees.First
import ProverAsm.Bus.X64.Balance.Trees.More
import ProverAsm.Bus.X64.Balance.Site
import ProverAsm.Heavy

/-!
# From the last side to the product trees' call (x86-64)

`enter_products`: from 3359 the three trees are copied to `2080`, the levels' iterators are dropped, all that only `build_leaves` holds is freed, the trees are copied to `272`, and `prove_products_with` is called (3466).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

def WE : Prop :=
  (∃ S0, run code jtF [] u0.i u0.S = some [⟨[], S0, .call "memcpy" 3369⟩] ∧ lfOk [8] 0 u0 0 [(0, 0, 8), (0, 280, 288), (0, 368, 376), (0, 472, 480), (0, 576, 584)] [(.rdi, .ptr 0 2088), (.rsi, .ptr 0 1400), (.rdx, .lit 288)]
    [(272, .lit 3), (360, .lit 3), (464, .lit 3)] S0 = true) ∧
  (∃ S0, run code jtF [] u1.i u1.S = some [⟨[], S0, .call levelsDropLabel 3371⟩] ∧ lfOk [] 0 u1 0 [(0, 0, 8)] [(.rdi, .ptr 0 280)] [] S0 = true) ∧
  (∃ S0, run code jtF [] u2.i u2.S = some [⟨[], S0, .call "memcpy" 3462⟩] ∧ lfOk [8] 0 u2 0 [(0, 0, 8), (0, 1896, 1904), (0, 1928, 1936)] [(.rdi, .ptr 0 280), (.rsi, .ptr 0 2088), (.rdx, .lit 288), (.rbx, .ptr 0 280)] [] S0 = true) ∧
  ∃ S0, run code jtF [] u3.i u3.S = some [⟨[], S0, .call proveProductsLabel 3467⟩] ∧ lfOk [] 0 u3 0 [(0, 0, 8), (0, 568, 576)] [(.rdi, .ptr 0 1400), (.rsi, va 0), (.rdx, va 1)] [] S0 = true

/-- What the code writes in the frame from 3359 on. -/
def enterL : List (Nat × Nat) := [(0, 0), (16, 24), (64, 72), (272, 568), (568, 576), (1888, 1896), (1920, 1928), (2080, 2368)]

/-- **The blocks that are left**: the caller's, the function's, the levels' and the ranges'. -/
def ownP (c : Call) (F : Fix) (V : Lev) (s : BusState) (O : Nat → BitVec 64 × Nat) : List (BitVec 64 × Nat) :=
  c.a.ps.heap.blocks ++ F.blocks c.a ++ (levBlocks V (levels2 c.a s) ++ (List.range 3).flatMap fun i ↦ vb 16 (O i))

/-- **At the entry of `prove_products_with`**, from the state `m0` behind the last side: the trees are at `272`. -/
structure AtEnter [Host] (k : Nat) (c : Call) (F : Fix) (V : Lev) (s : BusState) (O : Nat → BitVec 64 × Nat) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! proveProductsLabel
  back : retOf st.data = Host.addrOf (k + 3467)
  body : Body c σ' lines (ownP c F V s O) 8 st.data
  stay : Stay c enterL (psRegion c :: ownP c F V s O) m0 st.data
  copy : ∀ j v, j + 8 ≤ 288 → FW c m0 (1392 + j) v → FW c st.data (272 + j) v
  rdi : reg st.data .rdi = bf c.m0 1392
  rsi : reg st.data .rsi = bf c.m0 272
  rdx : reg st.data .rdx = balancePs c.m0

end

public section

theorem we_ok : WE := ⟨⟨_, v0, by decide +kernel⟩, ⟨_, v1, by decide +kernel⟩, ⟨_, v2, by decide +kernel⟩, ⟨_, v3, by decide +kernel⟩⟩

theorem groups_all {G : Grp} {gs : List (List ProverAsm.Model.Bus.Leaves.LeafBlock)} : G.blocks gs = vb 16 G.shapes ++ vb 24 G.buf ++ groupsFrom G (lenG gs) 0 gs.length := by
  unfold groupsFrom Grp.blocks
  rw [Nat.sub_zero, ← List.range_eq_range']
  rfl

/-- The blocks in the order of the frees. -/
theorem enter_perm {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {O : Nat → BitVec 64 × Nat} :
    (vb 24 ts ++ (groupsFrom G (lenG (groupsM c.a s)) 0 (groupsM c.a s).length ++ (vb 24 G.buf ++ (vb 16 G.shapes ++ (termsFrom B.terms 0 (lbsOf c.a s).length ++ (vb 88 B.buf ++ (vb 16 (B.cols, c.a.cols.length + 16) ++ ownP c F V s O))))))).Perm
      (ownT c F B V G ts s O 3 ++ []) := by
  unfold ownT blT ownP Blk.blocks lbBlocks
  rw [groups_all, ← termsFrom_all]
  refine List.perm_iff_count.mpr fun x ↦ ?_
  simp only [List.count_append, List.count_nil]
  omega

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k k' Sr : Nat}

/-- **From the last side to the product trees' call.** -/
theorem enter_products (hp : Placed code k) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (hS : 2504 ≤ c.S) (hfree : FreeSpec c.rt Sr) (hcpy : MemcpySpec c.rt Sr) (hpd : Placed ProverX64V3Clmul.Field.Gf264x3F192Enumerate.code k')
    (h : AtTrees k c F B V G ts s sp lines O st) (hr : Reaches s0 st) : Eventually (step1 Host.exe) (fun st' ↦ (∃ σ', AtEnter k c F V s O lines σ' st.data st') ∧ Reaches s0 st') st := by
  obtain ⟨⟨σ', h⟩, hpc⟩ := h
  have hS2 : 2464 ≤ c.S := by omega
  have bd := h.body
  obtain ⟨⟨S0, hw0, n0⟩, ⟨S1, hw1, n1⟩, ⟨S2, hw2, n2⟩, ⟨S3, hw3, n3⟩⟩ := we_ok
  have slot : ∀ o, rspOf c.m0 - BitVec.ofNat 64 2464 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = bf c.m0 o := fun o ↦ ProverAsm.Whir.Open.frame_slot (m0 := c.m0) (F := 2456) (n := 64) o
  have okr : ∀ r ∈ [(gotAddr "memcpy", 8)], RoR r := fun r hr ↦ .inr ⟨"memcpy", by decide +kernel, List.mem_singleton.mp hr⟩
  have gw : ∀ {σ1 : RtState} {own : List (BitVec 64 × Nat)} {m : MachineData}, Body c σ1 lines own 0 m → WordAt m.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 (Kraken.label! "memcpy").toBitVec.toNat := fun b ↦ (BitVec.add_zero (gotAddr "memcpy")).symm ▸ Body.got b (by decide +kernel)
  -- The trees go to their copy.
  refine tm_walkG hE bd hS2 hp [] [(gotAddr "memcpy", 8)] [] hw0 hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) .nil okr (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact ⟨rfl, gw bd⟩)
    (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨rfl, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  obtain ⟨K1, ⟨g1, g2, g3, -⟩, ⟨u1, u2, u3, -⟩⟩ := lf_out (rw := []) (rr := [(gotAddr "memcpy", 8)]) (vs := []) hl1 hk1 n0
  have s1 : Stay c [(0, 0), (272, 280), (360, 368), (464, 472), (568, 576)] (psRegion c :: (ownT c F B V G ts s O 3 ++ [])) st.data st1.data := K1.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
  refine Body.copy (o := 2080) (o2 := 1392) (n := 288) hcpy hE K1.body hSr hl1.2.2.1 (g1.trans (slot 2080)) (g2.trans (slot 1392)) (by rw [g3]; rfl) (by decide) (by decide) (by decide) (by decide) (hr.trans hr1) fun st2 p2 b2 s2 _ cp2 r2 ↦ ?_
  have p2 := p2.trans hl1.2.2.2
  -- The iterators are dropped.
  refine tm_walk hE b2 hS2 hp [] [] [] hw1 p2 rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨rfl, trivial⟩ ⟨fun st3 hl3 hr3 hk3 ↦ ?_, trivial⟩
  obtain ⟨K3, ⟨g4, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := []) hl3 hk3 n1
  have s3 : Stay c [(0, 0)] (psRegion c :: (ownT c F B V G ts s O 3 ++ [])) st2.data st3.data := K3.stay0 hE b2 (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
  have hdone : LevelsDoneAt st3.data.dmem (bf c.m0 272) := by
    have w : ∀ {o}, FW c st1.data o 3 → clear [(2080, 2080 + 288)] o = true → o + 8 ≤ 2528 → UsizeAt st3.data.dmem (bf c.m0 o) 3 := fun h h1 h2 ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt (s3.fw (s2.fw h h1 h2) rfl h2) (by decide)
    have w' : ∀ {o}, FW c st.data o 3 → clear [(0, 0), (272, 280), (360, 368), (464, 472), (568, 576)] o = true → clear [(2080, 2080 + 288)] o = true → o + 8 ≤ 2528 → UsizeAt st3.data.dmem (bf c.m0 o) 3 := fun h h0 h1 h2 ↦ w (s1.fw h h0 h2) h1 h2
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> refine ⟨3, ?_, ?_⟩ <;> rw [bf_off]
    · exact w u1 rfl (by omega)
    · exact w' h.ends.1 rfl rfl (by omega)
    · exact w u2 rfl (by omega)
    · exact w' h.ends.2.1 rfl rfl (by omega)
    · exact w u3 rfl (by omega)
    · exact w' h.ends.2.2 rfl rfl (by omega)
  refine Body.drop hpd hE K3.body hS hl3.2.2.1 (g4.trans (slot 272)) hdone (r2.trans hr3) fun σ4 st4 p4 b4 s4 r4 ↦ ?_
  have sA : Stay c [(0, 0), (272, 280), (360, 368), (464, 472), (568, 576), (2080, 2368)] (psRegion c :: (ownT c F B V G ts s O 3 ++ [])) st.data st4.data :=
    ⟨(((s1.fr.trans s2.fr).trans s3.fr).trans s4.fr).mono rfl, ((s1.own.trans s2.own).trans s3.own).trans s4.own⟩
  have rd : ∀ {y}, y ∈ ownT c F B V G ts s O 3 → y ∈ psRegion c :: (ownT c F B V G ts s O 3 ++ []) := fun h ↦ List.mem_cons_of_mem _ (List.mem_append_left _ h)
  -- The frees.
  refine (frees_run (K := ownP c F V s O) hfree hSr hp hE (blocksOk_keep hE bd b4 h.blocks sA rfl fun y hy ↦ rd (B_ownT hy)) (groupsOk_keep h.groups sA rfl fun y hy ↦ rd (G_ownT hy)) (tasksOk_keep h.tasks sA rfl fun y hy ↦ rd (ts_ownT hy))
    (p4.trans hl3.2.2.2) (Body.perm b4 enter_perm) r4).bind fun st5 ⟨p5, ⟨σ5, b5⟩, s5, r5⟩ ↦ ?_
  -- The trees go to the callee's argument.
  refine tm_walkG hE b5 hS2 hp [] [(gotAddr "memcpy", 8)] [] hw2 p5 rfl rfl (Nat.le_of_ble_eq_true rfl) (fun _ h ↦ absurd h List.not_mem_nil) .nil okr (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact ⟨rfl, gw b5⟩)
    (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨rfl, trivial⟩ ⟨fun st6 hl6 hr6 hk6 ↦ ?_, trivial⟩
  obtain ⟨K6, ⟨g5, g6, g7, g8, -⟩, -⟩ := lf_out (rw := []) (rr := [(gotAddr "memcpy", 8)]) (vs := []) hl6 hk6 n2
  have s6 : Stay c [(0, 0), (1888, 1896), (1920, 1928)] (psRegion c :: ownP c F V s O) st5.data st6.data := K6.stay0 hE b5 (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
  refine Body.copy (o := 272) (o2 := 2080) (n := 288) hcpy hE K6.body hSr hl6.2.2.1 (g5.trans (slot 272)) (g6.trans (slot 2080)) (by rw [g7]; rfl) (by decide) (by decide) (by decide) (by decide) (r5.trans hr6) fun st7 p7 b7 s7 v7 cp7 r7 ↦ ?_
  have rb : reg st7.data .rbx = bf c.m0 272 := (v7 _ rfl).trans (g8.trans (slot 272))
  -- The call.
  refine tm_walk hE b7 hS2 hp [] [] [bf c.m0 272, balancePs c.m0] hw3 (p7.trans hl6.2.2.2) rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; exact rb)
    (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact fw_val rfl (b7.argPs hE) rfl) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨rfl, trivial⟩
    ⟨fun st8 hl8 hr8 hk8 ↦ .done _ ⟨⟨σ5, ?_⟩, r7.trans hr8⟩, trivial⟩
  obtain ⟨K8, ⟨f1, f2, f3, -⟩, -⟩ := lf_out (rw := []) (rr := []) (vs := [bf c.m0 272, balancePs c.m0]) hl8 hk8 n3
  have s8 : Stay c [(0, 0), (560, 568)] (psRegion c :: ownP c F V s O) st7.data st8.data := K8.stay0 hE b7 (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
  have rk : ∀ {y}, y ∈ psRegion c :: ownP c F V s O → y ∈ psRegion c :: (ownT c F B V G ts s O 3 ++ []) := fun hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ List.mem_cons_self) fun hy ↦ List.mem_cons_of_mem _ (enter_perm.mem_iff.mp
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hy))))))))
  refine ⟨hl8.2.2.1, hl8.2.2.2, K8.body, ⟨(((((sA.fr.trans s5.fr).trans s6.fr).trans s7.fr).trans s8.fr)).mono rfl, ((((sA.own.sub fun _ ↦ rk).trans s5.own).trans s6.own).trans s7.own).trans s8.own⟩, fun j v hj hv ↦ ?_, f1.trans (slot 1392), f2, f3⟩
  have cl : ∀ (L : List (Nat × Nat)) (o : Nat), (∀ r ∈ L, r.2 ≤ o ∨ o + 8 ≤ r.1) → clear L o = true := fun L o h ↦ by
    simp only [clear, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq]
    exact fun r hr ↦ (h r hr).symm
  have mem2 : ∀ {P : Nat × Nat → Prop} {a b : Nat × Nat}, P a → P b → ∀ r ∈ [a, b], P r := fun ha hb r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ha
    · exact hb
  have h1 := cp2 j v hj (s1.fw hv (cl _ _ fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) (by omega))
  have h2 := s5.fw (s4.fw (s3.fw h1 (cl _ _ fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; simp only; omega) (by omega)) rfl (by omega)) (cl _ _ (mem2 (by simp only; omega) (by simp only; omega))) (by omega)
  have h3 := s6.fw h2 (cl _ _ fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only <;> omega) (by omega)
  exact s8.fw (cp7 j v hj h3) (cl _ _ (mem2 (by simp only; omega) (by simp only; omega))) (by omega)

end

#guard_axioms enter_products

end

end ProverAsm.Bus.X64.Balance.Trees
