module

public import ProverAsm.Bus.X64.Balance.Trees.Calls
public import ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import all ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Trees.First
import ProverAsm.Bus.X64.Balance.Trees.More
import ProverAsm.Heavy

/-!
# The frees behind the trees (x86-64)

`Left own m1 m`: the blocks `own` are held, and they and the frame are as in `m1`. `free_if` is a block that is freed if its capacity is not `0`. `terms_run` is the loop that frees the terms of a `Vec<LeafBlock>`; the code has it twice, with other registers (`TL`).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- **The blocks `own` are held**, and they and the frame are as in `m1`. -/
def Left [Kraken.Labels] (c : Call) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m1 m : MachineData) : Prop := (∃ σ', Body c σ' lines own 0 m) ∧ Stay c [] (psRegion c :: own) m1 m

/-- A template with the GOT slot of `free` behind the regions `ns`, which the walk reads only. -/
def frT (i : Nat) (ns : List Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) (al : List (Sym × Nat × Int)) : Cut2 :=
  tm i (ns ++ [8]) ns.length regs (⟨ns.length + 1, 0, 8, .label "free"⟩ :: words) [(gotLabel "free", ns.length + 1)] ret [] [] al

def cZ (i : Nat) : SBool := .cmp .eq .W64 (va i) (.lit 0)

/-- **The walk of `free_if`**: the capacity is the value `ci`, the address `di`, and the registers `ks` are given. -/
def FreeW (i : Nat) (ns : List Nat) (regs : List (Reg64 × Sym)) (words : List Write) (e0 ret ci di : Nat) (ks : List (Reg64 × Sym)) (al : List (Sym × Nat × Int) := []) : Prop :=
  ∃ S0 S1, run code jtF [e0] (frT i ns regs words ret al).i (frT i ns regs words ret al).S = some [⟨[(cZ ci, true)], S0, .at e0⟩, ⟨[(cZ ci, false)], S1, .call "free" ret⟩] ∧
    lfOk (ns ++ [8]) ns.length (frT i ns regs words ret al) 8 [] ks [] S0 = true ∧ lfOk (ns ++ [8]) ns.length (frT i ns regs words ret al) 0 [(0, 0, 8)] ((.rdi, va di) :: ks) [] S1 = true ∧ (ks.all fun p ↦ calleeSaved p.1) = true ∧ ns.length ≤ 19

/-- **A walk to one place** that gives the registers `ks`. -/
def HopW (i : Nat) (regs : List (Reg64 × Sym)) (t : Nat) (ks : List (Reg64 × Sym)) : Prop := ∃ S0, run code jtF [t] (tm i [] 0 regs []).i (tm i [] 0 regs []).S = some [⟨[], S0, .at t⟩] ∧ lfOk [] 0 (tm i [] 0 regs []) 8 [] ks [] S0 = true

/-- Registers as they are. -/
def sameR (rs : List Reg64) : List (Reg64 × Sym) := rs.map fun r ↦ (r, .reg r)

/-- **A loop that frees the terms of a `Vec<LeafBlock>`**: its head `h`, its latch `t`, the return `r` of its call, its exit `e`; `P` is the address of a block's terms' pointer, `N` the number of blocks left, `Q` the address of `free`, `K` what it keeps. -/
structure TL where
  h : Nat
  t : Nat
  r : Nat
  e : Nat
  P : Reg64
  N : Reg64
  Q : Reg64
  K : List Reg64

def cDone : SBool := .cmp .eq .W64 (.bin .sub .W64 (va 1) (.lit 1)) (.lit 0)

/-- The loop's walks. -/
def TL.Ok (L : TL) : Prop :=
  FreeW L.h [16] [(L.P, .ptr 1 8), (L.Q, .label "free")] [⟨1, 0, 8, va 0⟩, ⟨1, 8, 8, va 1⟩] L.t L.r 0 1 ([(L.P, .ptr 1 8), (L.Q, .label "free"), (L.N, .reg L.N)] ++ sameR L.K) ∧ HopW L.r [] L.t (sameR (L.P :: L.Q :: L.N :: L.K)) ∧
    ∃ S0 S1, run code jtF [L.h, L.e] (tm L.t [] 0 [(L.P, va 0), (L.N, va 1)] []).i (tm L.t [] 0 [(L.P, va 0), (L.N, va 1)] []).S = some [⟨[(cDone, true)], S0, .at L.e⟩, ⟨[(cDone, false)], S1, .at L.h⟩] ∧
      lfOk [] 0 (tm L.t [] 0 [(L.P, va 0), (L.N, va 1)] []) 8 [] (sameR (L.Q :: L.K)) [] S0 = true ∧
      lfOk [] 0 (tm L.t [] 0 [(L.P, va 0), (L.N, va 1)] []) 8 [] ([(L.P, .bin .add .W64 (.lit 88) (va 0)), (L.N, .bin .sub .W64 (va 1) (.lit 1))] ++ sameR (L.Q :: L.K)) [] S1 = true

/-- A group's loop, and that of all blocks. -/
def L1 : TL := ⟨3402, 3398, 3407, 3408, .rbx, .r15, .r13, [.r12, .rbp, .r14]⟩
def L2 : TL := ⟨3438, 3434, 3443, 3444, .r15, .r14, .r12, [.rbx]⟩

/-- The blocks of the terms from `j` on, of `n`. -/
def termsFrom (terms : Nat → BitVec 64 × Nat) (j n : Nat) : List (BitVec 64 × Nat) := (List.range' j (n - j)).flatMap fun i ↦ vb 48 (terms i)

/-- What the loop reads: each block's capacity and address of its terms, in the held block `b`. -/
def TermsIn (d : DataMem) (b : BitVec 64 × Nat) (terms : Nat → BitVec 64 × Nat) (n : Nat) : Prop := 88 * n ≤ b.2 ∧ ∀ j < n, UsizeAt d (off b.1 (88 * j)) (terms j).2 ∧ UsizeAt d (off b.1 (88 * j + 8)) (terms j).1.toNat

/-- The address of `free`. -/
def freeA [Kraken.Labels] : BitVec 64 := (Kraken.label! "free").toBitVec

/-- **The loop's head** before block `j`. -/
structure AtTerm [Host] (L : TL) (k : Nat) (c : Call) (lines : Nat → BitVec 64 × Nat) (b : BitVec 64 × Nat) (terms : Nat → BitVec 64 × Nat) (n : Nat) (R : List (BitVec 64 × Nat)) (m1 : MachineData) (kv : Reg64 → BitVec 64) (j : Nat) (st : MachineState) : Prop where
  left : Left c lines (termsFrom terms j n ++ R) m1 st.data
  pc : st.pc = Host.addrOf (k + L.h)
  P : reg st.data L.P = off b.1 (88 * j + 8)
  Q : reg st.data L.Q = freeA
  N : reg st.data L.N = N (n - j)
  K : ∀ r ∈ L.K, reg st.data r = kv r

end

public section

theorem l1_ok : L1.Ok := ⟨⟨_, _, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩, ⟨_, h3r, by decide +kernel⟩, ⟨_, _, h4, by decide +kernel, by decide +kernel⟩⟩
theorem l2_ok : L2.Ok := ⟨⟨_, _, i0, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩, ⟨_, i0r, by decide +kernel⟩, ⟨_, _, i1, by decide +kernel, by decide +kernel⟩⟩

section
variable {terms : Nat → BitVec 64 × Nat} {j n : Nat}

theorem termsFrom_all : termsFrom terms 0 n = (List.range n).flatMap fun i ↦ vb 48 (terms i) := by unfold termsFrom; rw [List.range_eq_range', Nat.sub_zero]

theorem termsFrom_end (h : n ≤ j) : termsFrom terms j n = [] := by unfold termsFrom; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem termsFrom_cons (h : j < n) : termsFrom terms j n = vb 48 (terms j) ++ termsFrom terms (j + 1) n := by
  unfold termsFrom
  rw [show n - j = (n - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

end

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own own' R : List (BitVec 64 × Nat)} {s0 st : MachineState} {m1 m2 m : MachineData} {k Sr : Nat}

theorem Left.perm (h : Left c lines own m1 m) (hp : own'.Perm own) : Left c lines own' m1 m :=
  ⟨h.1.imp fun _ b ↦ Body.perm b hp, h.2.fr, h.2.own.sub fun _ hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (hp.mem_iff.mp hx)⟩

theorem Left.fw (h : Left c lines own m1 m) {o v : Nat} (hw : FW c m1 o v) (ho : o + 8 ≤ 2528) : FW c m o v := h.2.fw hw rfl ho

/-- A word of a held block. -/
theorem Left.usize (h : Left c lines own m1 m) {b : BitVec 64 × Nat} {o v : Nat} (hb : b ∈ own) (ho : o + 8 ≤ b.2) (hu : UsizeAt m1.dmem (off b.1 o) v) : UsizeAt m.dmem (off b.1 o) v :=
  (Eqs.sub (h.2.held (n := b.2) (.inr ⟨_, List.mem_cons_of_mem _ hb, rfl, Nat.le_refl _⟩)) ho).usize hu

/-- Across a walk that writes the return address alone. -/
theorem Left.walk (hE : AtEntry c) (h : Left c lines own m1 m) (b : Body c σ' lines own 0 m) {rw' : List (BitVec 64 × Nat)} {lim : List (Nat × Nat × Nat)} {δ : Nat} (K : Kp c σ' lines own rw' lim δ m m2) (h0 : (lim.all fun p ↦ p.1 == 0) = true)
    (hL : ((frOf lim).all fun r ↦ Nat.ble r.2 r.1) = true) : Stay c [] (psRegion c :: own) m1 m2 := by
  have hst : Stay c [] (psRegion c :: own) m m2 := K.stay0 hE b (fun y hy ↦ List.mem_cons.mp hy) h0 (List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp hL r hr)))
  exact ⟨(h.2.fr.trans hst.fr).mono rfl, h.2.own.trans hst.own⟩

theorem got_word (b : Body c σ' lines own 0 m) : WordAt m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.label! "free").toBitVec.toNat := (BitVec.add_zero (gotAddr "free")).symm ▸ Body.got b (by decide +kernel)

/-- **A block that is freed if its capacity is not `0`.** -/
theorem free_if (hfree : FreeSpec c.rt Sr) (hSr : Sr + 2464 ≤ c.S) (hp : Placed code k) (hE : AtEntry c) {i sz e0 ret ci di : Nat} {ns : List Nat} {regs ks : List (Reg64 × Sym)} {words : List Write} {b : BitVec 64 × Nat} {al : List (Sym × Nat × Int)}
    (W : FreeW i ns regs words e0 ret ci di ks al) (rw' : List (BitVec 64 × Nat)) (vs : List (BitVec 64)) (h : Left c lines (vb sz b ++ R) m1 st.data) (hpc : st.pc = Host.addrOf (k + i)) (hns : ns = rw'.map (·.2)) (hrw : ∀ r ∈ rw', OwnPart (vb sz b ++ R) r)
    (hpw : rw'.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data))
    (hwords : ∀ x ∈ words, x.n = 8 ∧ WordAt st.data.dmem (((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data).base x.r + BitVec.ofNat 64 x.off) 8
      (x.v.eval ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data)).toNat)
    (hal : ∀ y ∈ al, y.1.eval ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data) = ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data).base y.2.1 + BitVec.ofInt 64 y.2.2)
    (hc : vs.getD ci 0 = N b.2) (hc' : b.2 < 2 ^ 64) (hd : vs.getD di 0 = b.1) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + e0) ∨ st'.pc = Host.addrOf (k + ret)) ∧ Left c lines R m1 st'.data ∧
      AllOf (fun p : Reg64 × Sym ↦ reg st'.data p.1 = p.2.eval ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data)) ks ∧ Reaches s0 st') st := by
  obtain ⟨S0, S1, hw, n0, n1, hks, h19⟩ := W
  obtain ⟨σ', bd⟩ := h.1
  have hlen : ns.length = rw'.length := by rw [hns, List.length_map]
  have gv : ∀ j, (va j).eval ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data) = vs.getD j 0 := fun j ↦ by
    show gh c.m0 _ vs (40 + j) = _
    unfold gh
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hns8 : ns ++ [8] = (rw' ++ [(gotAddr "free", 8)]).map (fun r : BitVec 64 × Nat ↦ r.2) := by rw [List.map_append, hns]; rfl
  have hl20 : (rw' ++ [(gotAddr "free", 8)]).length ≤ 20 := by rw [List.length_append, ← hlen]; exact Nat.succ_le_succ h19
  have hgb : ((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data).base (ns.length + 1) = gotAddr "free" := by
    have hrs := tm_regionsG (al := al) (i := i) (w := ns.length) (ret := ret) (regs := regs) (words := ⟨ns.length + 1, 0, 8, .label "free"⟩ :: words) (labels := [(gotLabel "free", ns.length + 1)]) (vregs := []) (bounds := []) (m0 := c.m0) (vs := vs) hns8 hl20
    show (((tm i (ns ++ [8]) ns.length regs (⟨ns.length + 1, 0, 8, .label "free"⟩ :: words) [(gotLabel "free", ns.length + 1)] ret [] [] al).regions (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs))[ns.length + 1]?.map (·.1)).getD 0 = _
    rw [hrs, List.getElem?_cons_succ, hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine tm_walkG hE bd (by omega) hp rw' [(gotAddr "free", 8)] vs hw hpc hns8 hlen hl20 hrw hpw (fun r hr ↦ .inr ⟨"free", by decide +kernel, List.mem_singleton.mp hr⟩) hregs (fun x hx ↦ ?_) (fun p hp' ↦ by obtain rfl := List.mem_singleton.mp hp'; exact hgb)
    hal (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ ?_, fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨rfl, ?_⟩
      show WordAt _ (((frT i ns regs words ret al).envAt k (gh c.m0 (rw' ++ [(gotAddr "free", 8)]) vs) st.data).base (ns.length + 1) + BitVec.ofNat 64 0) 8 _
      rw [hgb]
      exact got_word bd
    · exact hwords x hx
  · obtain ⟨K, g, -⟩ := lf_out (rw := rw') (rr := [(gotAddr "free", 8)]) (vs := vs) hl1 hk1 n0 (by decide) hns8 hl20
    have e := of_decide_eq_true (eq_dec (show CmpOp.eq.apply .W64 ((va ci).eval _) (BitVec.ofNat 64 0) = true from hl1.2.1.1)).symm
    have e : N b.2 = BitVec.ofNat 64 0 := ((gv ci).trans hc).symm.trans e
    have e : b.2 = 0 := (N_inj hc' (by decide)).mp e
    have hs := h.walk hE bd K rfl rfl
    have hv : vb sz b = [] := ite_eq_left e
    rw [hv, List.nil_append] at hs K
    exact .done _ ⟨.inl hl1.2.2, ⟨⟨σ', K.body⟩, hs⟩, g, hr.trans hr1⟩
  · obtain ⟨K, ⟨gd, g⟩, -⟩ := lf_out (rw := rw') (rr := [(gotAddr "free", 8)]) (vs := vs) hl1 hk1 n1 (by decide) hns8 hl20
    have e := of_decide_eq_false (eq_dec (show CmpOp.eq.apply .W64 ((va ci).eval _) (BitVec.ofNat 64 0) = false from hl1.2.1.1)).symm
    have e : N b.2 ≠ BitVec.ofNat 64 0 := fun h ↦ e (((gv ci).trans hc).trans h)
    have e : b.2 ≠ 0 := fun h ↦ e (congrArg N h)
    have hs := h.walk hE bd K rfl rfl
    have hv : vb sz b = [(b.1, sz * b.2)] := ite_eq_right e
    have hnd := own_nodup bd.call
    rw [hv] at hs K hnd
    have hf : ([(b.1, sz * b.2)] ++ R).filter (· ≠ (b.1, sz * b.2)) = R := by
      have h1 := (List.nodup_cons.mp hnd).1
      rw [List.singleton_append, List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun e ↦ h1 (e ▸ hx)
    refine Body.free (b := (b.1, sz * b.2)) hfree hE K.body hSr List.mem_cons_self hl1.2.2.1 (gd.trans ((gv di).trans hd)) (hr.trans hr1) fun σ2 st2 p2 b2 t2 v2 r2 ↦ ?_
    rw [hf] at b2 t2
    refine .done _ ⟨.inr (p2.trans hl1.2.2.2), ⟨⟨σ2, b2⟩, ⟨(hs.fr.trans t2.fr).mono rfl, (hs.own.sub fun _ hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)).trans t2.own⟩⟩, ?_, r2⟩
    exact allOf_intro fun p hp' ↦ (v2 _ (List.all_eq_true.mp hks p hp')).trans (mem_of_allOf g hp')

/-- **A walk to one place.** -/
theorem hop (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) {i t : Nat} {regs ks : List (Reg64 × Sym)} (W : HopW i regs t ks) (vs : List (BitVec 64)) (h : Left c lines own m1 st.data) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval ((tm i [] 0 regs []).envAt k (gh c.m0 ([] ++ []) vs) st.data)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + t) ∧ Left c lines own m1 st'.data ∧ AllOf (fun p : Reg64 × Sym ↦ reg st'.data p.1 = p.2.eval ((tm i [] 0 regs []).envAt k (gh c.m0 ([] ++ []) vs) st.data)) ks ∧ Reaches s0 st') st := by
  obtain ⟨S0, hw, n0⟩ := W
  obtain ⟨σ', bd⟩ := h.1
  refine tm_walk hE bd hS hp [] [] vs hw hpc rfl rfl (Nat.zero_le _) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) hregs (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial⟩ ⟨fun st1 hl1 hr1 hk1 ↦ ?_, trivial⟩
  obtain ⟨K, g, -⟩ := lf_out (rw := []) (rr := []) (vs := vs) hl1 hk1 n0
  exact .done _ ⟨hl1.2.2, ⟨⟨σ', K.body⟩, h.walk hE bd K rfl rfl⟩, g, hr.trans hr1⟩

theorem sameR_of {rs : List Reg64} {E : Env} {m : MachineData} (h : AllOf (fun p : Reg64 × Sym ↦ reg m p.1 = p.2.eval E) (sameR rs)) : ∀ r ∈ rs, reg m r = E.regs r := fun r hr ↦ mem_of_allOf h (List.mem_map.mpr ⟨r, hr, rfl⟩)

end

#guard_axioms free_if
#guard_axioms hop

end

end ProverAsm.Bus.X64.Balance.Trees
