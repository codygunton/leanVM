module

public import ProverAsm.Bus.X64.Products.Children.Send
public import ProverAsm.Bus.X64.Products.Children.Fold
import ProverAsm.Bus.X64.Products.Children.Walks
import all ProverAsm.Bus.X64.Products.Children.Walks
import all ProverAsm.Bus.X64.Products.Children.FoldWalks
import ProverAsm.Bus.X64.Products.Round.SendFacts
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Heavy

/-!
# The two challenges and the three values (2762 to 2998)

- `Chals`: the challenges in the vector registers, as the fold's loop has them.
- `turn`: one tree's value. `turns`: the draws and the three values.
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack rcSize RcAt VecHdr)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk xor64)
open ProverAsm.Bus.X64.Products.Round (Vec2 Vec2.of Vec2.ok)
open ProverAsm.Field.Lanes (tabV tab0 tab1)
open ProverAsm.Model.Gkr (interp)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- A challenge in three vector registers (`chalV`). -/
structure Chal (v0 v1 v2 : RegMm) (c : E) (m : MachineData) : Prop where
  a : Vec2 (m.zmms.get512 v0) (lwk 0 c) (lwk 1 c)
  b : Vec2 (m.zmms.get512 v1) (lwk 2 c) (lwk 1 c ^^^ lwk 0 c)
  c : Vec2 (m.zmms.get512 v2) (lwk 2 c ^^^ lwk 0 c) (lwk 2 c ^^^ lwk 1 c)

/-- **Both challenges.** -/
structure Chals (low high : E) (m : MachineData) : Prop where
  low : Chal .mm0 .mm1 .mm2 low m
  high : Chal .mm3 .mm4 .mm5 high m

/-- The leaf has the challenges in their registers. -/
def chalsOk (S : SState) : Bool := (chalV .mm0 .mm1 .mm2 lowS ++ chalV .mm3 .mm4 .mm5 highS).all fun p ↦ decide (S.vreg p.1 = some p.2)

section
variable [Host] {env : Env} {m : MachineData} {low high : E}

theorem Chal.ok {v0 v1 v2 : RegMm} {x : Nat → Sym} {c : E} (h : Chal v0 v1 v2 c m) (hx : ∀ i < 3, (x i).eval env = lwk i c) : ∀ p ∈ chalV v0 v1 v2 x, VecOk env p.2 (m.zmms.get512 p.1) := fun p hp ↦ by
  simp only [chalV, List.mem_cons, List.not_mem_nil, or_false] at hp
  have e : ∀ i < 3, ∀ j < 3, (ProverAsm.Bus.X64.ProductsInto.Kernel.xo (x i) (x j)).eval env = lwk i c ^^^ lwk j c := fun i hi j hj ↦ by
    show BinOp.apply .xor .W64 ((x i).eval env) ((x j).eval env) = _
    rw [xor64, hx i hi, hx j hj]
  rcases hp with rfl | rfl | rfl
  · exact h.a.ok (hx 0 (by decide)) (hx 1 (by decide))
  · exact h.b.ok (hx 2 (by decide)) (e 1 (by decide) 0 (by decide))
  · exact h.c.ok (e 2 (by decide) 0 (by decide)) (e 2 (by decide) 1 (by decide))

theorem Chal.of {v0 v1 v2 : RegMm} {x : Nat → Sym} {c : E} (h : ∀ p ∈ chalV v0 v1 v2 x, VecOk env p.2 (m.zmms.get512 p.1)) (hx : ∀ i < 3, (x i).eval env = lwk i c) : Chal v0 v1 v2 c m := by
  have e : ∀ i < 3, ∀ j < 3, (ProverAsm.Bus.X64.ProductsInto.Kernel.xo (x i) (x j)).eval env = lwk i c ^^^ lwk j c := fun i hi j hj ↦ by
    show BinOp.apply .xor .W64 ((x i).eval env) ((x j).eval env) = _
    rw [xor64, hx i hi, hx j hj]
  have a := Vec2.of (h (v0, [x 0, x 1]) (.head _))
  have b := Vec2.of (h (v1, [x 2, _]) (.tail _ (.head _)))
  have c' := Vec2.of (h (v2, [_, _]) (.tail _ (.tail _ (.head _))))
  rw [hx 0 (by decide), hx 1 (by decide)] at a
  rw [hx 2 (by decide), e 1 (by decide) 0 (by decide)] at b
  rw [e 2 (by decide) 0 (by decide), e 2 (by decide) 1 (by decide)] at c'
  exact ⟨a, b, c'⟩

theorem Chals.of {S : SState} (hm : Match env S m) (h : chalsOk S = true) (hl : ∀ i < 3, env.vars (20 + i) = lwk i low) (hh : ∀ i < 3, env.vars (23 + i) = lwk i high) : Chals low high m := by
  have h := List.all_eq_true.mp h
  exact ⟨.of (x := lowS) (fun p hp ↦ hm.vregs _ _ (of_decide_eq_true (h p (List.mem_append_left _ hp)))) hl, .of (x := highS) (fun p hp ↦ hm.vregs _ _ (of_decide_eq_true (h p (List.mem_append_right _ hp)))) hh⟩

theorem Chals.ok (h : Chals low high m) (hl : ∀ i < 3, env.vars (20 + i) = lwk i low) (hh : ∀ i < 3, env.vars (23 + i) = lwk i high) :
    ∀ p ∈ chalV .mm0 .mm1 .mm2 lowS ++ chalV .mm3 .mm4 .mm5 highS, VecOk env p.2 (m.zmms.get512 p.1) := fun p hp ↦
  (List.mem_append.mp hp).elim (h.low.ok (x := lowS) hl p) (h.high.ok (x := highS) hh p)

end

/-- The first half of the turn `t`: what its leaf has. -/
def firstHalf (t : Nat) (S : SState) : Bool :=
  PathLeaf S 8 [] turnL && (halfOk S && chalsOk S) && (decide (S.vreg .mm15 = some tabV) && decide (S.reg .rax = some (.lit (16 + 104 * t))) && decide (S.reg .rcx = some (.ptr 0 (2968 + 24 * t))))

/-- The second half of the turn `t`: what its leaf has. -/
def secondHalf (t : Nat) (S : SState) : Bool :=
  PathLeaf S 8 [(2944 + 24 * t, 2968 + 24 * t)] turnL && (turnOk t S && chalsOk S) && (decide (S.reg .rax = some (.lit (16 + 104 * (t + 1)))) && decide (S.reg .rcx = some (.ptr 0 (2968 + 24 * (t + 1 : Nat)))))

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {hold l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {low high : E}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- The head of the turn `t`. -/
structure TurnAt (m0 : MachineData) (low high : E) (t : Nat) (m : MachineData) : Prop where
  chals : Chals low high m
  rax : reg m .rax = BitVec.ofNat 64 (16 + 104 * t)
  rcx : reg m .rcx = gf m0 (2960 + 24 * t)

omit [Host] in
theorem rcx_int (t : Nat) : (2968 + 24 * (t : Int)) = ((2960 + 24 * t + 8 : Nat) : Int) := by push_cast; ring

variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
  (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(".LCPI384_6", reduceNibbles)])) (hT : TablesAt m0 S [(".LCPI384_6", reduceNibbles)])
include H hp Rt hT

set_option maxHeartbeats 1000000 in
/-- **One tree's value.** -/
theorem turn {t n : Nat} (ht : t < 3) {p : BitVec 64} {Tb : Array E} (P : Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hrow : RowAt S m0 (1808 + 104 * t) p Tb st.data) (hpb : ∃ b ∈ l1 ++ pv.block 1 ++ l2, ∀ q, InRange p 96 q → InRange b.1 b.2 q)
    (h : TurnAt m0 low high t st.data) {K0 K1 G : SState} {cs : List (SBool × Bool)}
    (hF : run productsCode jumpTargets cutsF (atF t).i (atF t).S = some [⟨[(.or (.cmp .ult .W64 (.var 30) (.lit 3)) (.cmp .eq .W64 (.var 30) (.lit 3)), true)], K0, .at 8823⟩,
      ⟨[(.or (.cmp .ult .W64 (.var 30) (.lit 3)) (.cmp .eq .W64 (.var 30) (.lit 3)), false)], K1, .at 2950⟩])
    (hG : run productsCode jumpTargets cutsF (atG t).i (atG t).S = some [⟨cs, G, .at n⟩]) (ok0 : PathLeaf K0 8 [] turnL = true) (ok1 : firstHalf t K1 = true) (ok2 : secondHalf t G = true)
    (hpc : st.pc = Host.addrOf (k + 2848)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + n) → Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → TurnAt m0 low high (t + 1) st'.data → FrSame m0 [(2944 + 24 * t, 2968 + 24 * t)] st.data.dmem st'.data.dmem →
      (∀ l < 3, FW m0 st'.data (2944 + 24 * t + 8 * l) (lwk l (kidVal Tb low high)).toNat) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [firstHalf, Bool.and_eq_true, decide_eq_true_eq] at ok1
  obtain ⟨⟨o1, o2, o3⟩, ⟨o4, o5⟩, o6⟩ := ok1
  simp only [secondHalf, Bool.and_eq_true, decide_eq_true_eq] at ok2
  obtain ⟨⟨q1, q2, q3⟩, q4, q5⟩ := ok2
  let a : BitVec 64 := (Kraken.label! ".LCPI384_6").toBitVec
  obtain ⟨sa, al, tw⟩ := table_seen H P.kept Rt hT
  have hap : Apart p 96 a 16 := by
    obtain ⟨b, hb, hin⟩ := hpb
    refine ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by decide) hrow.seen.noWrap sa.noWrap fun q h1 h2 ↦ ?_
    exact ro_own P.kept Rt hb ⟨_, List.mem_singleton_self _, h2⟩ (hin q h1)
  let vs : List (BitVec 64) := [p, a] ++ (List.range 3).map (fun i ↦ lwk i low) ++ (List.range 3).map (fun i ↦ lwk i high) ++ [0, 0, 0, 0, BitVec.ofNat 64 4] ++ (List.range 12).map fun j ↦ lwk (j % 3) ((row Tb).getD (j / 3) 0)
  have v1 : ∀ i < 3, ghosts m0 vs (20 + i) = lwk i low := fun i hi ↦ by interval_cases i <;> rfl
  have v2 : ∀ i < 3, ghosts m0 vs (23 + i) = lwk i high := fun i hi ↦ by interval_cases i <;> rfl
  have v3 : ∀ j < 12, ghosts m0 vs (31 + j) = lwk (j % 3) ((row Tb).getD (j / 3) 0) := fun j hj ↦ by interval_cases j <;> rfl
  have hrs : (atF t).regions (ghosts m0 vs) = frameReg m0 :: [(p, 96), (a, 16)] := rfl
  have b1 : ((atF t).envAt k (ghosts m0 vs) st.data).base 1 = p := base_at (i := 0) hrs rfl
  have b2 : ((atF t).envAt k (ghosts m0 vs) st.data).base 2 = a := base_at (i := 1) hrs rfl
  have w1 := hrow.ptr
  have w2 := hrow.len
  rw [show 1808 + 104 * t + 8 = 1816 + 104 * t by omega] at w1
  rw [show 1808 + 104 * t + 16 = 1824 + 104 * t by omega] at w2
  refine P.run H (psIn g m0) hp hF hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr hap) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact b2) (fun _ h ↦ by cases h)
    (h.chals.ok v1 v2) (fun q hq ↦ ?_) ⟨trivial, trivial, trivial⟩ hs
    ⟨⟨8, [], depth m0, ok0, by omega, fun st1 hl _ _ _ _ ↦ absurd hl.2.1.1 ?_⟩, ⟨8, [], depth m0, o1, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hrow.seen, sa]
  · simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h.rax
    · rw [rcx_int]; exact h.rcx.trans (frame_ptr H hrs _).symm
  · rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl
      · refine frame_in H hrs (.of w1 (congrArg BitVec.toNat ?_))
        show Env.base _ 1 + BitVec.ofInt 64 0 = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact frame_in H hrs (.ofNat w2)
      · rw [b2]; exact tw 0 (by decide)
      · rw [b2]; exact tw 1 (by decide)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
      have hj := List.mem_range.mp hj
      rw [b1]
      have := hrow.words (j / 3) (by omega) (j % 3) (Nat.mod_lt _ (by decide))
      rw [show 24 * (j / 3) + 8 * (j % 3) = 8 * j by omega, ← v3 j hj] at this
      exact this
  · rw [List.mem_singleton.mp hq]
    show (BinOp.apply .and .W64 (((atF t).envAt k (ghosts m0 vs) st.data).base 2 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [b2]
    exact and_mask_lt (n := 4) (by decide) al
  · show ¬ ((CmpOp.ult.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 3) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 3)) = true)
    decide
  -- the two folds at the first challenge
  let A := interp ((row Tb).getD 0 0) ((row Tb).getD 1 0) low
  let B := interp ((row Tb).getD 2 0) ((row Tb).getD 3 0) low
  obtain ⟨x, y, x1, x2, y1, y2, hxy⟩ := half_vals hl.1 o2 (c := fun i ↦ (row Tb).getD i 0) (low := low) (fun i hi l hl' ↦ by
    have := v3 (3 * i + l) (by omega)
    rw [show (3 * i + l) % 3 = l by omega, show (3 * i + l) / 3 = i by omega, ← Nat.add_assoc] at this
    exact this) v1
  have c1 := Chals.of hl.1 o3 v1 v2
  have vA := Vec2.of (hl.1.vregs _ _ x1)
  have vB := Vec2.of (hl.1.vregs _ _ y1)
  have vT := Vec2.of (hl.1.vregs _ _ o4)
  rw [(hxy 0 (by decide)).1, (hxy 1 (by decide)).1] at vA
  rw [(hxy 0 (by decide)).2, (hxy 1 (by decide)).2] at vB
  let us : List (BitVec 64) := [0, 0] ++ (List.range 3).map (fun i ↦ lwk i low) ++ (List.range 3).map (fun i ↦ lwk i high) ++ [lwk 0 A, lwk 1 A, lwk 2 A, lwk 0 A ^^^ lwk 0 B, lwk 1 A ^^^ lwk 1 B, lwk 2 A ^^^ lwk 2 B]
  have u1 : ∀ i < 3, ghosts m0 us (20 + i) = lwk i low := fun i hi ↦ by interval_cases i <;> rfl
  have u2 : ∀ i < 3, ghosts m0 us (23 + i) = lwk i high := fun i hi ↦ by interval_cases i <;> rfl
  have hrs2 : (atG t).regions (ghosts m0 us) = frameReg m0 :: [] := rfl
  refine P1.run H (psIn g m0) hp hG hrs2 (fun _ h ↦ by cases h) .nil hl.2.2 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) ⟨trivial, trivial⟩ hs1
    ⟨⟨8, [(2944 + 24 * t, 2968 + 24 * t)], depth m0, q1, by omega, fun st2 hl2 hs2 P2 f2 _ ↦ ?_⟩, trivial⟩
  · simp only [atG, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm
    · exact tmpl_reg hl o5
    · refine (tmpl_reg hl o6).trans ?_
      rw [rcx_int]; exact (frame_ptr H hrs _).trans (frame_ptr H hrs2 _).symm
    · exact x2.trans (hxy 2 (by decide)).1
    · exact y2.trans (hxy 2 (by decide)).2
  · rcases List.mem_append.mp hq with hq | hq
    · exact c1.ok u1 u2 q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact vA.ok rfl rfl
      · exact vB.ok rfl rfl
      · exact vT.ok rfl rfl
  · refine cont st2 hl2.2.2 P2 ⟨.of hl2.1 q3 u1 u2, tmpl_reg hl2 q4, (tmpl_reg hl2 q5).trans ?_⟩ (f1.trans f2) (fun l hl' ↦ ?_) hs2
    · rw [rcx_int]; exact frame_ptr H hrs2 _
    · have := turn_vals hl2.1 q2 (show ((atG t).regions (ghosts m0 us))[0]? = some (frameReg m0) from rfl) (by show 2976 + 24 * t ≤ 3080; omega) (A := A) (B := B) (high := high)
        (fun i hi ↦ by interval_cases i <;> rfl) (fun i hi ↦ by interval_cases i <;> rfl) u2 hl'
      rw [show 2952 + 24 * t + 8 * l = 2944 + 24 * t + 8 * l + 8 by omega, H.slot] at this
      exact this

set_option maxHeartbeats 1000000 in
/-- **The challenges are drawn and the three values computed** (2762 to 2998). -/
public theorem turns (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    {p : Fin 3 → BitVec 64} {Tb : Fin 3 → Array E} (P : Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data)
    (hrow : ∀ t : Fin 3, ∀ (st' : MachineState) sp', Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp' bytes st'.data → RowAt S m0 (1808 + 104 * t.val) (p t) (Tb t) st'.data)
    (hpb : ∀ t, ∃ b ∈ l1 ++ pv.block 1 ++ l2, ∀ q, InRange (p t) 96 q → InRange b.1 b.2 q) (hbx : reg st.data .rbx = reg m0 .rdx) (hpc : st.pc = Host.addrOf (k + 2762)) (hs : Reaches s0 st)
    (cont : ∀ st' low sp1 high sp2, sampled sp = (low, sp1) → sampled sp1 = (high, sp2) → st'.pc = Host.addrOf (k + 2998) → Path' turnL hold h0 lines (depth m0) l1 l2 σ' pv sp2 bytes st'.data →
      EsAt st'.data.dmem (gf m0 1472) [low] → EsAt st'.data.dmem (gf m0 672) [high] → EsAt st'.data.dmem (gf m0 2944) (kidVals Tb low high) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have base1 : ∀ {i ret : Nat} {xs : List (Reg64 × Sym)} {d : MachineData}, (Sym.ptr 1 0).eval ((drawCut i ret xs []).envAt k (ghosts m0 [reg m0 .rdx]) d) = reg m0 .rdx := fun {i ret xs d} ↦ by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [base_at (A := drawCut i ret xs []) (i := 0) (r := (reg m0 .rdx, 8)) rfl rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine P.draw H (psIn g m0) hD hDS Rc hrc hp (xs := [(.rbx, .ptr 1 0)]) (ws := []) (vs := []) (o := 1472) (by decide) wD0 (keep := [.rbx]) (by decide +kernel) rfl hpc
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact hbx.trans base1.symm) (fun _ h ↦ by cases h) hs fun st1 hpc1 P1 e1 f1 r1 hs1 ↦ ?_
  have hbx1 := (r1 .rbx (.head _)).trans hbx
  refine P1.draw H (psIn g m0) hD hDS Rc hrc hp (xs := [(.rbx, .ptr 1 0)]) (ws := []) (vs := []) (o := 672) (by decide) wD1 (keep := [.rbx]) (by decide +kernel) rfl hpc1
    (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact hbx1.trans base1.symm) (fun _ h ↦ by cases h) hs1 fun st2 hpc2 P2 e2 f2 r2 hs2 ↦ ?_
  have e1 := Ag.es e1 (f2.ag (o := 1472) (n := 24 * 1) rfl (by decide))
  generalize hc1 : sampled sp = c1 at *
  generalize hc2 : sampled c1.2 = c2 at *
  have hrs : atC.regions (ghosts m0 ([0, 0] ++ (List.range 3).map (fun i ↦ lwk i c1.1) ++ (List.range 3).map fun i ↦ lwk i c2.1)) = frameReg m0 :: [] := rfl
  have a1 := fun m hm ↦ es_frame e1 (e := 0) (m := m) (Nat.zero_lt_succ 0) hm
  have a2 := fun m hm ↦ es_frame e2 (e := 0) (m := m) (Nat.zero_lt_succ 0) hm
  refine P2.run H (psIn g m0) hp wC hrs (fun _ h ↦ by cases h) .nil hpc2 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (bounds_ok H hrs (bs := [(1472, 16), (672, 16)]) (by decide))
    ⟨trivial, trivial⟩ hs2 ⟨⟨8, [], depth m0, by decide +kernel, by omega, fun st3 hl hs3 P3 f3 _ ↦ ?_⟩, trivial⟩
  · rw [List.mem_singleton.mp hp']
    exact (P2.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
  · simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [frame_in H hrs (.of (a1 0 (by decide)) rfl), frame_in H hrs (.of (a1 1 (by decide)) rfl), frame_in H hrs (.of (a1 2 (by decide)) rfl), frame_in H hrs (.of (a2 0 (by decide)) rfl),
      frame_in H hrs (.of (a2 1 (by decide)) rfl), frame_in H hrs (.of (a2 2 (by decide)) rfl)]
  have t0 : TurnAt m0 c1.1 c2.1 0 st3.data := ⟨.of hl.1 (by decide +kernel) (fun i hi ↦ by interval_cases i <;> rfl) fun i hi ↦ by interval_cases i <;> rfl, tmpl_reg hl (show wC.S0.reg .rax = some (.lit 16) by decide +kernel),
    (tmpl_reg hl (show wC.S0.reg .rcx = some (.ptr 0 ((2960 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs 2960)⟩
  refine turn H hp Rt hT (t := 0) (by decide) P3 (hrow 0 _ _ P3) (hpb 0) t0 wF0 wG0 (by decide +kernel) (by decide +kernel) (by decide +kernel) hl.2.2 hs3 fun st4 hpc4 P4 t1 f4 v0 hs4 ↦ ?_
  refine turn H hp Rt hT (t := 1) (by decide) P4 (hrow 1 _ _ P4) (hpb 1) t1 wF1 wG1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hpc4 hs4 fun st5 hpc5 P5 t2 f5 v1 hs5 ↦ ?_
  refine turn H hp Rt hT (t := 2) (by decide) P5 (hrow 2 _ _ P5) (hpb 2) t2 wF2 wG2 (by decide +kernel) (by decide +kernel) (by decide +kernel) hpc5 hs5 fun st6 hpc6 P6 t3 f6 v2 hs6 ↦ ?_
  have f := ((f3.trans f4).trans f5).trans f6
  refine cont st6 c1.1 c1.2 c2.1 c2.2 rfl hc2 hpc6 P6 (Ag.es e1 (f.ag (o := 1472) (n := 24 * 1) rfl (by decide))) (Ag.es e2 (f.ag (o := 672) (n := 24 * 1) rfl (by decide))) (frame_es H (Nat.le_of_ble_eq_true rfl) fun e he l hl' ↦ ?_) hs6
  have he : e < 3 := he
  rw [show 2944 + (24 * e + 8 * l) = 2944 + 24 * e + 8 * l by omega]
  interval_cases e
  · exact f6.word (by interval_cases l <;> rfl) (by omega) (f5.word (by interval_cases l <;> rfl) (by omega) (v0 l hl'))
  · exact f6.word (by interval_cases l <;> rfl) (by omega) (v1 l hl')
  · exact v2 l hl'

end

#guard_axioms turns

end ProverAsm.Bus.X64.Products.Children
