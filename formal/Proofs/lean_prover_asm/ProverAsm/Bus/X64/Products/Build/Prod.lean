module

public import ProverAsm.Bus.X64.Products.Build.Tail
public import ProverAsm.Bus.X64.Products.Build.Arith
import ProverAsm.Bus.X64.Products.Build.ProdWalks
import ProverAsm.Bus.X64.Products.Closure.KitAbs
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Bus.X64.FoldWindow.RowStep
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A tree's levels: the two products in the code itself

- `row_chain`, `root_chain`: the steps of `Build/ProdWalks.lean` in a run, from the scalars' limbs to those of the product.
- `last_row`: the last row's product is stored (`LastRow`). `root_row`: the root is stored (`RootRow`).
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (RD)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

theorem facts_prod (x : Nat → E) (σ : List (Nat × Sym)) (F F' : List (Nat × Fact RD)) (spec : Nat → Nat → Nat → List (TermD (Lf RD))) : factsOk (prodA x) σ F F' spec = factsOk A0 σ F F' spec := rfl

/-- A ghost that is a limb. -/
theorem lim_val {x : Nat → E} {F : List (Nat × Fact RD)} {g : Nat → BitVec 64} (h : FactsHold (prodA x) F g) {j m : Nat} {a : RD} (hm : (j, Fact.lim [a] m 0) ∈ F) : g j = lwk m (pVal x a) := by
  have h1 : g j = xsD _ (lims (prodA x) [a] m 0) := h _ hm
  rw [h1, xsD_lims]
  show lwk m (([a] : List RD).map fun b ↦ pVal x b).sum = _
  rw [List.map_singleton, List.sum_singleton]

/-- Facts that are limbs. -/
theorem facts_of {x : Nat → E} {g : Nat → BitVec 64} {F : List (Nat × Fact RD)} (h : ∀ q ∈ F, ∃ a m, q.2 = .lim [a] m 0 ∧ g q.1 = lwk m (pVal x a)) : FactsHold (prodA x) F g := by
  rintro ⟨j, f⟩ hq
  obtain ⟨a, m, rfl, e⟩ := h _ hq
  show g j = xsD _ (lims (prodA x) [a] m 0)
  rw [xsD_lims]
  refine e.trans ?_
  show _ = lwk m (([a] : List RD).map fun b ↦ pVal x b).sum
  rw [List.map_singleton, List.sum_singleton]

/-- **A reduction in a register**: its value. -/
theorem redJ_eval [Kraken.Labels] {env : Env} {lo hi : Nat} {T : Sym} (h : redJ lo hi T = true) : T.eval env = ProverAsm.Field.Lanes.red (env.vars lo) (env.vars hi) := by
  simp only [redJ, List.any_eq_true, List.mem_range] at h
  obtain ⟨j, hj, sh, hsh, hs⟩ := h
  have hmk : ∀ y : Sym, (jn (ProverAsm.Bus.X64.ProductsInto.Kernel.shr60 y)).eval env = y.eval env >>> 60 := fun y ↦ by rw [eval_jn]; exact ProverAsm.Bus.X64.ProductsInto.Kernel.shr64 _ (by decide)
  have hvl : vlaneAt [Sym.var hi, .var hi, .var hi, .var hi] j = .var hi := by
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hred : (ProverAsm.Bus.X64.Rms.redV (fun y ↦ jn (ProverAsm.Bus.X64.ProductsInto.Kernel.shr60 y)) (.var lo) (.var hi) j sh).eval env = (redM (fun y ↦ jn (ProverAsm.Bus.X64.ProductsInto.Kernel.shr60 y)) (.var lo) [.var hi, .var hi, .var hi, .var hi] j).eval env := by
    simp only [ProverAsm.Bus.X64.Rms.redV, redM, ProverAsm.Bus.X64.ProductsInto.Kernel.xo, Sym.eval, hvl, ProverAsm.Bus.X64.Rms.shVars_eval hsh]
  rw [sameXor_eval hs, hred, redM_eval hmk _ (by rfl) hj, hvl]
  rfl

/-- A limb that is reduced in a register. -/
theorem red_val [Kraken.Labels] {x : Nat → E} {F : List (Nat × Fact RD)} {σe : List (Nat × Sym)} {env : Env} (h : FactsHold (prodA x) F env.vars) {j lo hi : Nat} {P : RD} (hr : (σe.lookup j).any (redJ lo hi) = true)
    (h1 : (lo, Fact.net P 2 0 false) ∈ F) (h2 : (hi, Fact.net P 2 0 true) ∈ F) : gOf σe env j = lwk 2 (pVal x P) := by
  cases hT : σe.lookup j with
  | none => rw [hT] at hr; cases hr
  | some T =>
    rw [hT] at hr
    rw [gOf_some hT, redJ_eval hr]
    obtain ⟨l1, n1, v1⟩ := h _ h1
    obtain ⟨l2, n2, v2⟩ := h _ h2
    rw [v1, v2]
    exact red_netOf (prodA_ok x) (by decide) n1 n2

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {d0 : DataMem} {k : Nat} {rs : List (BitVec 64 × Nat)} {A B : Cut2} {g g0 : Nat → BitVec 64} {s0 st st' : MachineState} {R : MachineState → Prop} {x : Nat → E}

local notation "Chain'" => ChainAt rt S σ T pool wp tb cell sc blocks W m0 σ' lines own [] d0 k rs
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- **A step**: the leaf is at the next template, its facts hold, and the other ghosts are as they were. -/
theorem prod_step (H : Home') (h : Chain' A g st) (hx : ∀ r ∈ fixP, g r = g0 r) {F F' : List (Nat × Fact RD)} (hF : FactsHold (prodA x) F g) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hst : lf.stop = .at B.i) {σe : List (Nat × Sym)}
    (hok : chainOk σe A B lf.S [] [] = true) (hf : factsOk A0 σe F F' (fun _ _ _ ↦ []) = true) (hfix : fixOk σe = true) (hA : ∀ q ∈ A.rs, q.1 ∈ fixP) (hal : B.aliases = [])
    (hbd : ∀ (g' : Nat → BitVec 64) (d : MachineData), B.regions g' = frameReg m0 :: rs → ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2) :
    Chain' B (gOf σe (A.envAt k g st.data)) st' ∧ (∀ r ∈ fixP, gOf σe (A.envAt k g st.data) r = g0 r) ∧ FactsHold (prodA x) F' (gOf σe (A.envAt k g st.data)) := by
  have fx : ∀ r ∈ fixP, gOf σe (A.envAt k g st.data) r = g0 r := fun r hr ↦ (gOf_none (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hfix r hr))).trans (hx r hr)
  have hrs : B.regions (gOf σe (A.envAt k g st.data)) = frameReg m0 :: rs := by
    rw [← h.regions]
    have e : A.rs = B.rs := by
      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.1.2
    show B.rs.map _ = A.rs.map _
    rw [← e]
    exact List.map_congr_left fun q hq ↦ by rw [fx _ (hA q hq), hx _ (hA q hq)]
  exact ⟨h.next H hl hst hok (fun q hq ↦ by rw [hal] at hq; cases hq) (hbd _ _ hrs), fx, factsOk_inv (prodA_ok x) ((facts_prod x _ _ _ _).trans hf) hF fun _ _ _ h ↦ by cases h⟩

theorem no_bounds (hB : B.bounds = []) : ∀ (g' : Nat → BitVec 64) (d : MachineData), B.regions g' = frameReg m0 :: rs → ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := fun _ _ _ q hq ↦ by rw [hB] at hq; cases hq

/-- **The last row's product**, from its limbs. -/
theorem row_chain (H : Home') (hp : Placed productsCode k) (h : Chain' rowS g0 st) (F0 : FactsHold (prodA x) Frow g0) {a : BitVec 64} (h3 : rs[2]? = some (a, 32)) (ha : a.toNat % 32 = 0) (hs : Reaches s0 st)
    (cont : ∀ st' g', Chain' r989 g' st' → (∀ r ∈ fixP, g' r = g0 r) → g' 180 = lwk 0 (pVal x (.p 2)) → g' 181 = lwk 1 (pVal x (.p 2)) → g' 182 = lwk 2 (pVal x (.p 2)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hr : ∀ q ∈ rowS.rs, q.1 ∈ fixP := by decide
  refine h.step H hp a1 ⟨trivial, trivial⟩ hs ⟨fun st1 l1 s1 ↦ ?_, trivial⟩
  obtain ⟨c1, x1, F1⟩ := prod_step H h (fun _ _ ↦ rfl) F0 l1 rfl a1_ok a1_facts a1_fix hr rfl fun g' d hg q hq ↦ by
    rw [List.mem_singleton.mp hq]
    exact align_ok (base_at (i := 2) hg h3) (.inl ⟨ha, rfl⟩)
  refine c1.step H hp a2 ⟨trivial, trivial⟩ s1 ⟨fun st2 l2 s2 ↦ ?_, trivial⟩
  obtain ⟨c2, x2, F2⟩ := prod_step H c1 x1 F1 l2 rfl a2_ok a2_facts a2_fix hr rfl (no_bounds rfl)
  refine c2.step H hp a3 ⟨trivial, trivial⟩ s2 ⟨fun st3 l3 s3 ↦ ?_, trivial⟩
  obtain ⟨c3, x3, F3⟩ := prod_step H c2 x2 F2 l3 rfl a3_ok a3_facts a3_fix hr rfl (no_bounds rfl)
  refine c3.step H hp a4 ⟨trivial, trivial⟩ s3 ⟨fun st4 l4 s4 ↦ ?_, trivial⟩
  obtain ⟨c4, x4, F4⟩ := prod_step H c3 x3 F3 l4 rfl a4_ok a4_facts a4_fix hr rfl (no_bounds rfl)
  refine c4.step H hp a5 ⟨trivial, trivial⟩ s4 ⟨fun st5 l5 s5 ↦ ?_, trivial⟩
  obtain ⟨c5, x5, F5⟩ := prod_step H c4 x4 F4 l5 rfl a5_ok a5_facts a5_fix hr rfl (no_bounds rfl)
  exact cont st5 _ c5 x5 (lim_val F5 (.head _)) (lim_val F5 (.tail _ (.head _))) (red_val F4 a5_red (by simp [F967]) (by simp [F967])) s5

/-- **The root's product**, from its limbs. -/
theorem root_chain (H : Home') (hp : Placed productsCode k) (h : Chain' rootS g0 st) (F0 : FactsHold (prodA x) Froot g0) {a : BitVec 64} (h1 : rs[0]? = some (a, 16)) (ha : a.toNat % 16 = 0) (hs : Reaches s0 st)
    (cont : ∀ st' g', Chain' o1181 g' st' → (∀ r ∈ fixP, g' r = g0 r) → g' 140 = lwk 0 (pVal x (.p 0)) → g' 141 = lwk 1 (pVal x (.p 0)) → g' 120 = lwk 2 (pVal x (.p 0)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hr : ∀ q ∈ rootS.rs, q.1 ∈ fixP := by decide
  refine h.step H hp b1 ⟨trivial, trivial⟩ hs ⟨fun st1 l1 s1 ↦ ?_, trivial⟩
  obtain ⟨c1, x1, F1⟩ := prod_step H h (fun _ _ ↦ rfl) F0 l1 rfl b1_ok b1_facts b1_fix hr rfl fun g' d hg q hq ↦ by
    rw [List.mem_singleton.mp hq]
    exact align_ok (base_at (i := 0) hg h1) (.inr ⟨ha, rfl⟩)
  refine c1.step H hp b2 ⟨trivial, trivial⟩ s1 ⟨fun st2 l2 s2 ↦ ?_, trivial⟩
  obtain ⟨c2, x2, F2⟩ := prod_step H c1 x1 F1 l2 rfl b2_ok b2_facts b2_fix hr rfl (no_bounds rfl)
  refine c2.step H hp b3 ⟨trivial, trivial⟩ s2 ⟨fun st3 l3 s3 ↦ ?_, trivial⟩
  obtain ⟨c3, x3, F3⟩ := prod_step H c2 x2 F2 l3 rfl b3_ok b3_facts b3_fix hr rfl (no_bounds rfl)
  refine cont st3 _ c3 x3 (lim_val F3 (.head _)) (lim_val F3 (.tail _ (.head _))) ?_ s3
  exact (gOf_none (by decide +kernel)).trans (red_val F1 b2_red (by simp [F1146, Froot]) (by simp [F1146, Froot]))

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem prod_consts : (∀ j ∈ [4, 5, 6], lcp j ∈ productsRodata) ∧ (lcp 4).2.length = 32 ∧ (lcp 5).2.length = 32 ∧ (lcp 6).2.length = 16 ∧ tableAlign (lcp 5).1 = 32 ∧ tableAlign (lcp 6).1 = 16 ∧
    (lcp 4).1 = ".LCPI384_4" ∧ (lcp 5).1 = ".LCPI384_5" ∧ (lcp 6).1 = ".LCPI384_6" := by decide +kernel

omit [Host] in
theorem prod_words : ∀ x ∈ [(4, 0, 0), (4, 8, 0), (4, 16, 1), (4, 24, 0), (5, 0, ProverAsm.Field.Lanes.tab0), (5, 8, ProverAsm.Field.Lanes.tab1), (5, 16, ProverAsm.Field.Lanes.tab0), (5, 24, ProverAsm.Field.Lanes.tab1),
      (6, 0, ProverAsm.Field.Lanes.tab0), (6, 8, ProverAsm.Field.Lanes.tab1)],
    ∀ i < 8, (lcp x.1).2[x.2.1 + i]? = some (Sym.byteOf (BitVec.ofNat 64 x.2.2) i) := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- **The root is stored** (1132 to 1183). -/
theorem root_row (X : Cx rt S Sr σ T pool wp tb cell sc g m0 k) : RootRow rt S σ T pool wp tb cell sc g m0 k := by
  intro B u P h0 lines lv xs q x y σ' s0 st R F hs cont
  have H := X.home
  have Q := F.hold
  obtain ⟨hc, -, -, l6, -, a6, -, -, n6⟩ := prod_consts
  obtain ⟨s6, t6, v6⟩ := tab_seen X Q.kept (hc 6 (by decide)) l6 (by decide)
  rw [a6] at t6
  let L6 := (Kraken.Labels.label! (lcp 6).1).toBitVec
  let X2 : Nat → E := fun k ↦ if k = 0 then x else y
  let vs : List (BitVec 64) := [L6, 0, 0, 0, 0, 0, BitVec.ofNat 64 (2 ^ 59), 0] ++ List.replicate 14 0 ++ [q, rspOf m0 - 8#64] ++ List.replicate 8 0 ++ [lwk 0 x, lwk 1 x, lwk 2 x, lwk 0 y, lwk 1 y, lwk 2 y]
  have hrs : rootS.regions (ghosts m0 vs) = frameReg m0 :: [(L6, 16)] := rfl
  have cw := fun o v (hx : (6, o, v) ∈ _) ↦ prod_words (6, o, v) hx
  have hM : Match (rootS.envAt k (ghosts m0 vs) st.data) rootS.S st.data := Cut2.match_of (fun p hp ↦ by
      simp only [rootS, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(Q.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, F.rax, F.x2, F.y2, F.r12, Q.rbp]) (fun w hw i hi ↦ by
      have hw2 : ByteWord st.data.dmem ((rootS.envAt k (ghosts m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (rootS.envAt k (ghosts m0 vs) st.data)) := by
        simp only [rootS, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [frame_in H hrs (.of F.x0 rfl), frame_in H hrs (.of F.x1 rfl), frame_in H hrs (.of F.y0 rfl), frame_in H hrs (.of F.y1 rfl), at_word (i := 0) hrs rfl (v6 0 8 _ (cw 0 _ (by decide))) rfl, at_word (i := 0) hrs rfl (v6 8 8 _ (cw 8 _ (by decide))) rfl]
      have := hw2 i hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this) (fun p hp ↦ by rw [List.mem_singleton.mp hp]; exact (base_at (i := 0) hrs rfl).trans (by rw [← n6])) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact align_ok (base_at (i := 0) hrs rfl) (.inr ⟨t6, rfl⟩)
      · exact bounds_ok H hrs (by decide) p hp)
  have hch : ChainAt rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines _ [] st.data.dmem k [(L6, 16)] rootS (ghosts m0 vs) st :=
    ⟨F.pc, Q.kept, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, hrs, fun r hr ↦ by have : r < 1 := hr; interval_cases r; decide, fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s6, hM⟩
  have hF : FactsHold (prodA X2) Froot (ghosts m0 vs) := facts_of fun z hz ↦ by
    simp only [Froot, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨.v 0, 0, rfl, rfl⟩, ⟨.v 0, 1, rfl, rfl⟩, ⟨.v 0, 2, rfl, rfl⟩, ⟨.v 1, 0, rfl, rfl⟩, ⟨.v 1, 1, rfl, rfl⟩, ⟨.v 1, 2, rfl, rfl⟩]
  refine root_chain H X.placed hch hF rfl t6 hs fun st1 g1 c1 x1 e0 e1 e2 hs1 ↦ ?_
  have hp0 : pVal X2 (.p 0) = x * y := by simp [pVal, sc4, X2]
  rw [hp0] at e0 e1 e2
  have rg : ∀ {r v}, o1181.S.reg r = some v → reg st1.data r = v.eval (o1181.envAt k g1 st1.data) := fun h ↦ c1.m.regs _ _ h
  have Q1 := Q.twin H c1.kept ((rg (r := .rbp) (v := .var 41) rfl).trans ((x1 41 (by decide)).trans Q.rbp.symm)) c1.frame (by unfold within; rfl) c1.same
  have hqb : (q, 24) ∈ (q, 24) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_self
  have hnd := List.nodup_cons.mp (own_nodup Q1.kept)
  let vs2 : List (BitVec 64) := [q, 0, 0, 0, 0, 0, BitVec.ofNat 64 (2 ^ 59), 0, 0, 0, 0, 0, lwk 0 (x * y), lwk 1 (x * y), lwk 2 (x * y)]
  have hrs2 : storeO.regions (ghosts m0 vs2) = frameReg m0 :: [(q, 24)] := rfl
  refine Q1.walk H X.placed storeO_ok (fs := []) (ms := []) (c := (q, 24)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H Q1.kept hqb) (List.pairwise_singleton _ _) c1.pc
    ⟨(rg (r := .rax) (v := .var 120) rfl).trans e2, ((rg (r := .rbx) (v := .var 40) rfl).trans (x1 40 (by decide))).trans (ptr0 (i := 0) hrs2 rfl).symm, (rg (r := .r12) (v := .var 24) rfl).trans (x1 24 (by decide)), trivial⟩ trivial (fun _ h ↦ by cases h) trivial trivial
    (fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      have hv := c1.m.vregs .mm0 [.var 140, .var 141] rfl
      intro j hj
      refine (hv j hj).trans ?_
      have : j < 8 := by have hj : 64 * j < 512 := hj; omega
      interval_cases j
      exacts [e0, e1, rfl, rfl, rfl, rfl, rfl, rfl]) (fun _ h ↦ by cases h) (.inr ⟨hqb, fun h ↦ hnd.1 (List.mem_append_right _ h)⟩)
    (fun w hw p hp b n hb z hz ↦ by rw [List.mem_singleton.mp hw] at hp; rw [List.mem_singleton.mp hp, hrs2] at hb; cases hb; exact hz) hs1 ⟨fun st2 G2 hs2 hlv2 ↦ ?_, trivial⟩
  obtain ⟨Q2, sm⟩ := hlv2 rfl
  obtain ⟨-, -, -, r2, -, z2⟩ := G2.live rfl
  have hw2 : ∀ j < 3, Runtime.WordAt st2.data.dmem (q + BitVec.ofNat 64 (8 * j)) 8 (lwk j (x * y)).toNat := fun j hj ↦ by
    interval_cases j
    · exact mem_of_allOf z2 (a := (1, 0, .var 30)) (.head _) _ 24 (by rw [hrs2]; rfl)
    · exact mem_of_allOf z2 (a := (1, 8, .var 31)) (.tail _ (.head _)) _ 24 (by rw [hrs2]; rfl)
    · exact mem_of_allOf z2 (a := (1, 16, .var 32)) (.tail _ (.tail _ (.head _))) _ 24 (by rw [hrs2]; rfl)
  refine cont st2 ⟨G2.stop _ rfl, Q2, F.lev.keep fun b hb z hz ↦ ?_, esAt_of_words (own_live Q2.kept hqb).2.1 fun e he m hm ↦ ?_, r2.1.trans (ptr0 (i := 0) hrs2 rfl), r2.2.1⟩ hs2
  · have hbm : b ∈ (q, 24) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_of_mem _ (List.mem_append_left _ hb)
    exact (sm z (Q1.kept.own_stk H hbm hz) fun _ hx ↦ hnd.1 (own_eq Q1.kept hbm hqb hz hx ▸ List.mem_append_left _ hb)).trans (c1.same z (Q.kept.own_stk H hbm hz))
  · obtain rfl : e = 0 := by simpa using he
    rw [Nat.mul_zero, Nat.zero_add]
    exact hw2 m hm

open ProverAsm.Model.Gkr (prod4One) in
set_option maxHeartbeats 4000000 in
/-- **The last row's product is stored** (861 to 992). -/
theorem last_row (X : Cx rt S Sr σ T pool wp tb cell sc g m0 k) : LastRow rt S σ T pool wp tb cell sc g m0 k := by
  intro B u P h0 lines i lv xs q σ' s0 st R r hi h4 hs cont
  have H := X.home
  have Q := r.hold
  have hv := r.lev.hdr i hi
  have hvl := r.lev.val i hi
  have hcap := hv.le
  have hcb : ((lv i).ptr, 24 * (lv i).cap) ∈ (q, 24 * capOf (xs i).length) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_of_mem _ (List.mem_append_left _ (lv_mem (i := i) hi (by rw [block_one (by omega)]; exact List.mem_cons_self)))
  have l1 := own_live Q.kept hcb
  simp only at l1
  have hpc : st.pc = Host.addrOf (k + 861) := by rw [r.pc, ite_eq_right h4]
  have r12 := r.r12; have rbx := r.rbx; have r13 := r.r13; have r10 := r.r10
  have hqb : (q, 24 * capOf (xs i).length) ∈ (q, 24 * capOf (xs i).length) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_self
  let X3 : Nat → E := fun j ↦ (xs i).getD (4 * ((xs i).length / 4) + j) 1
  have hX : ∀ j, (xs i).length % 4 ≤ j → X3 j = 1 := fun j hj ↦ by
    show (xs i).getD _ 1 = 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hlimb : ∀ j < 3 * ((xs i).length % 4), Runtime.WordAt st.data.dmem (off (lv i).ptr (24 * (4 * ((xs i).length / 4))) + BitVec.ofNat 64 (8 * j)) 8 (lwk (j % 3) (X3 (j / 3))).toNat := fun j hj ↦ by
    have h1 := esAt_words hvl (e := 4 * ((xs i).length / 4) + j / 3) (m := j % 3) (by omega) (Nat.mod_lt _ (by decide))
    rw [show 24 * (4 * ((xs i).length / 4) + j / 3) + 8 * (j % 3) = 24 * (4 * ((xs i).length / 4)) + 8 * j by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at h1
    have e1 : (xs i).getD (4 * ((xs i).length / 4) + j / 3) 0 = X3 (j / 3) := by
      show _ = (xs i).getD _ 1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [e1] at h1; exact h1
  have hval : prod4One (xs i).toArray ((xs i).length / 4) = pVal X3 (.p 2) := by
    have e1 : ∀ j, (xs i).toArray.getD j 1 = (xs i).getD j 1 := fun j ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    rw [prod4One, e1, e1, e1, e1]
    show _ = sc4 X3 0 * sc4 X3 1 * (sc4 X3 2 * sc4 X3 3)
    have e3 : sc4 X3 3 = X3 3 := (hX 3 (by omega)).symm
    rw [e3]
    rfl
  have hnext : nextOf (xs i) = rowsOf (xs i) ++ [pVal X3 (.p 2)] := by rw [nextOf_split, ite_eq_right h4, hval]
  generalize hPV : pVal X3 (.p 2) = pv at *
  generalize hN : (xs i).length = N at *
  have hN59 : N < 2 ^ 59 := by omega
  obtain ⟨c1, c2, c3, c4, c5⟩ := cap_facts (N := N) (by omega)
  let a := off (lv i).ptr (24 * (4 * (N / 4)))
  obtain ⟨n, hn⟩ : ∃ n, N % 4 = n := ⟨_, rfl⟩
  rw [hn] at hlimb hX r10
  have hn0 : 0 < n := by omega
  have hn4 : n < 4 := by omega
  -- the row's scalars are loaded
  let vs : List (BitVec 64) := [a, 0, 0, BitVec.ofNat 64 N, BitVec.ofNat 64 (N / 4), 0, BitVec.ofNat 64 ((N + 3) / 4), P, (lv i).ptr, 0, 0, 0] ++ (List.range 9).map fun j ↦ lwk (j % 3) (X3 (j / 3))
  have hrs : (row n).regions (ghosts m0 vs) = frameReg m0 :: [(a, 24 * n)] := rfl
  have hoff : BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 576460752303423484) = BitVec.ofNat 64 (4 * (N / 4)) := andm hN59
  have hgj : ∀ j < 9, ghosts m0 vs (30 + j) = lwk (j % 3) (X3 (j / 3)) := fun j hj ↦ by interval_cases j <;> rfl
  have hult : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (N / 4)) (BitVec.ofNat 64 ((N + 3) / 4)) = true := by rw [cmp_ult (by omega) (by omega) rfl]; exact decide_eq_true (by omega)
  have sa : Seen S m0 st.data.dmem (a, 24 * n) := (own_seen H Q.kept hcb).part (o := 24 * (4 * (N / 4))) (k := 24 * n) (by simp only; omega) (by omega)
  refine Q.walk H X.placed (row_ok n hn4 hn0) (fs := [(1440, m59)]) (ms := (List.range (3 * n)).map fun i ↦ ⟨1, 8 * i, 8, .var (30 + i)⟩) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sa) (List.pairwise_singleton _ _) hpc ⟨rbx, r.r15, r12, r13, r.r14, r10, trivial⟩ ⟨at_num r.w1440, trivial⟩ (fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      exact at_word (i := 0) hrs rfl (.of (hlimb j hj) rfl) (hgj j (by omega))) trivial ⟨by
      show BinOp.add.apply .W64 (lv i).ptr (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 576460752303423484)) (BinOp.mul.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 576460752303423484)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hoff]
      exact (rowPtr (lv i).ptr (4 * (N / 4))).trans ((BitVec.add_zero _).symm.trans (congrArg (· + BitVec.ofInt 64 0) (base_at (i := 0) hrs rfl).symm)), trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
    (fun w hw p hp ↦ by simp only [wRow, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) hs ⟨fun st1 G1 _ _ ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
  · exfalso
    have hc := G1.conds.1
    by_cases h1 : n = 1
    · rw [ite_eq_left h1] at hc
      have hc : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (N / 4)) (BitVec.ofNat 64 ((N + 3) / 4))) = true := hc
      rw [hult] at hc; cases hc
    · rw [ite_eq_right h1] at hc
      have hc : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (N / 4)) (BitVec.ofNat 64 ((N + 3) / 4)) = false := hc
      rw [hult] at hc; cases hc
  obtain ⟨Q1, sm1⟩ := hlv1 rfl
  obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
  have so1 := same_of H Q.kept fun q hq ↦ sm1 q hq fun h ↦ absurd rfl h
  have hlim : ∀ i' j', i' < 3 → j' < 3 → (limS n i' j').eval ((row n).envAt k (ghosts m0 vs) st.data) = lwk j' (X3 i') := fun i' j' h1 h2 ↦ by
    unfold limS
    by_cases h : i' < n
    · rw [ite_eq_left h]
      have := hgj (3 * i' + j') (by omega)
      rw [show (3 * i' + j') % 3 = j' by omega, show (3 * i' + j') / 3 = i' by omega, ← Nat.add_assoc] at this
      exact this
    · rw [ite_eq_right h, hX i' (by omega)]
      by_cases h0 : j' = 0
      · subst h0; exact (ProverAsm.Bus.X64.FoldWindow.lwk_one 0).symm
      · rw [ite_eq_right h0]; exact (limbs_one j' h2 h0).symm
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, -⟩ := r1
  have hraxv : BinOp.add.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 576460752303423484)) (BinOp.mul.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 576460752303423484)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (3 * (4 * (N / 4))) := by
    rw [hoff, Lin.mul_apply, Lin.add_apply, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
  -- the product
  obtain ⟨hcn, l4, l5, -, a5, -, n4, n5, -⟩ := prod_consts
  obtain ⟨s4, -, v4⟩ := tab_seen X Q1.kept (hcn 4 (by decide)) l4 (by decide)
  obtain ⟨s5, t5, v5⟩ := tab_seen X Q1.kept (hcn 5 (by decide)) l5 (by decide)
  rw [a5] at t5
  let L4 := (Kraken.Labels.label! (lcp 4).1).toBitVec
  let L5 := (Kraken.Labels.label! (lcp 5).1).toBitVec
  let vs2 : List (BitVec 64) := [a, L4, L5, 0, BitVec.ofNat 64 (N / 4), 0, BitVec.ofNat 64 ((N + 3) / 4), P, (lv i).ptr] ++ List.replicate 13 0 ++ [BitVec.ofNat 64 (3 * (4 * (N / 4))), rspOf m0 - 8#64] ++ List.replicate 8 0 ++
    [lwk 0 (X3 0), lwk 1 (X3 0), lwk 2 (X3 0), lwk 0 (X3 1), lwk 1 (X3 1), lwk 2 (X3 1), lwk 0 (X3 2), lwk 1 (X3 2), lwk 2 (X3 2), 1#64]
  have hrs2 : rowS.regions (ghosts m0 vs2) = frameReg m0 :: [(a, 24), (L4, 32), (L5, 32)] := rfl
  have cw := fun j o v (hx : (j, o, v) ∈ _) ↦ prod_words (j, o, v) hx
  have row0 : ∀ j < 3, ByteWord st1.data.dmem (a + BitVec.ofNat 64 (8 * j)) 8 (lwk j (X3 0)) := fun j hj ↦ by
    have h1 := hlimb j (by omega)
    rw [show j % 3 = j by omega, show j / 3 = 0 by omega] at h1
    refine .of (h1.of_agree fun z hz ↦ so1 _ hcb _ ?_) rfl
    show InRange (lv i).ptr (24 * (lv i).cap) (off (lv i).ptr (24 * (4 * (N / 4))) + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 z)
    rw [off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hM : Match (rowS.envAt k (ghosts m0 vs2) st1.data) rowS.S st1.data := Cut2.match_of (fun p hp ↦ by
      simp only [rowS, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(Q1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm, g1.trans hraxv, g11, g2.trans (hlim 1 0 (by decide) (by decide)), g3.trans (hlim 1 1 (by decide) (by decide)), g4.trans (hlim 1 2 (by decide) (by decide)),
        g5.trans (hlim 2 0 (by decide) (by decide)), g6.trans (hlim 2 1 (by decide) (by decide)), g7.trans (hlim 2 2 (by decide) (by decide)), g8, g9, g10, Q1.rbp]) (fun w hw i hi ↦ by
      have hw2 : ByteWord st1.data.dmem ((rowS.envAt k (ghosts m0 vs2) st1.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (rowS.envAt k (ghosts m0 vs2) st1.data)) := by
        simp only [rowS, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [at_word (i := 0) hrs2 rfl (row0 0 (by decide)) rfl, at_word (i := 0) hrs2 rfl (row0 1 (by decide)) rfl, at_word (i := 0) hrs2 rfl (row0 2 (by decide)) rfl, at_word (i := 1) hrs2 rfl (v4 0 8 _ (cw 4 0 _ (by decide))) rfl,
          at_word (i := 1) hrs2 rfl (v4 8 8 _ (cw 4 8 _ (by decide))) rfl, at_word (i := 1) hrs2 rfl (v4 16 8 _ (cw 4 16 _ (by decide))) rfl, at_word (i := 1) hrs2 rfl (v4 24 8 _ (cw 4 24 _ (by decide))) rfl,
          at_word (i := 2) hrs2 rfl (v5 0 8 _ (cw 5 0 _ (by decide))) rfl, at_word (i := 2) hrs2 rfl (v5 8 8 _ (cw 5 8 _ (by decide))) rfl, at_word (i := 2) hrs2 rfl (v5 16 8 _ (cw 5 16 _ (by decide))) rfl,
          at_word (i := 2) hrs2 rfl (v5 24 8 _ (cw 5 24 _ (by decide))) rfl]
      have := hw2 i hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this) (fun p hp ↦ by
      simp only [rowS, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (base_at (i := 1) hrs2 rfl).trans (by rw [← n4])
      · exact (base_at (i := 2) hrs2 rfl).trans (by rw [← n5])) (fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      show BinOp.add.apply .W64 (lv i).ptr (BinOp.mul.apply .W64 (BitVec.ofNat 64 (3 * (4 * (N / 4)))) (BitVec.ofNat 64 8)) = _
      rw [Lin.mul_apply, Lin.add_apply, ← BitVec.ofNat_mul, show 3 * (4 * (N / 4)) * 8 = 24 * (4 * (N / 4)) by omega]
      exact (BitVec.add_zero _).symm.trans (congrArg (· + BitVec.ofInt 64 0) (base_at (i := 0) hrs2 rfl).symm)) (fun _ h ↦ by cases h) (fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      exact align_ok (base_at (i := 2) hrs2 rfl) (.inl ⟨t5, rfl⟩))
  have hch : ChainAt rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines ((q, 24 * capOf N) :: (lvOwn g.D P lv ++ restO B g u)) [] st1.data.dmem k [(a, 24), (L4, 32), (L5, 32)] rowS (ghosts m0 vs2) st1 := by
    refine ⟨G1.stop _ rfl, Q1.kept, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, hrs2, fun r hr ↦ by have : r < 3 := hr; interval_cases r <;> decide, fun r hr ↦ ?_, hM⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [(own_seen H Q1.kept hcb).part (o := 24 * (4 * (N / 4))) (k := 24) (by simp only; omega) (by decide), s4, s5]
  have hF : FactsHold (prodA X3) Frow (ghosts m0 vs2) := facts_of fun z hz ↦ by
    simp only [Frow, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨.v 0, 0, rfl, rfl⟩, ⟨.v 0, 1, rfl, rfl⟩, ⟨.v 0, 2, rfl, rfl⟩, ⟨.v 1, 0, rfl, rfl⟩, ⟨.v 1, 1, rfl, rfl⟩, ⟨.v 1, 2, rfl, rfl⟩, ⟨.v 2, 0, rfl, rfl⟩, ⟨.v 2, 1, rfl, rfl⟩, ⟨.v 2, 2, rfl, rfl⟩,
      ⟨.v 3, 0, rfl, (ProverAsm.Bus.X64.FoldWindow.lwk_one 0).symm⟩]
  refine row_chain H X.placed hch hF rfl t5 hs1 fun st2 g' c2' x1 e0 e1 e2 hs2 ↦ ?_
  rw [hPV] at e0 e1 e2
  have rg : ∀ {r v}, r989.S.reg r = some v → reg st2.data r = v.eval (r989.envAt k g' st2.data) := fun h ↦ c2'.m.regs _ _ h
  have Q2 := Q1.twin H c2'.kept ((rg (r := .rbp) (v := .var 41) rfl).trans ((x1 41 (by decide)).trans Q1.rbp.symm)) c2'.frame (by unfold within; rfl) c2'.same
  have hnd := List.nodup_cons.mp (own_nodup Q2.kept)
  have lq := own_live Q2.kept hqb
  simp only at lq
  have w160 : FW m0 st2.data 160 q.toNat := c2'.frame.word rfl (by decide) (f1.word rfl (by decide) r.w160)
  let vs3 : List (BitVec 64) := [off q (24 * (N / 4)), 0, 0, 0, BitVec.ofNat 64 (N / 4), 0, BitVec.ofNat 64 ((N + 3) / 4), P, 0, q, 0, 0, lwk 0 pv, lwk 1 pv, lwk 2 pv]
  have hrs3 : storeR.regions (ghosts m0 vs3) = frameReg m0 :: [(off q (24 * (N / 4)), 24)] := rfl
  have e22 : g' 22 = BitVec.ofNat 64 (N / 4) := x1 22 (by decide)
  have inq : ∀ x, InRange (off q (24 * (N / 4))) 24 x → InRange q (24 * capOf N) x := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := inr_off hx
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by omega)
  refine Q2.walk H X.placed storeR_ok (fs := [(160, .var 27)]) (ms := []) (c := (q, 24 * capOf N)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H Q2.kept hqb).part (by simp only; omega) (by decide))
    (List.pairwise_singleton _ _) c2'.pc
    ⟨(rg (r := .rax) (v := .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) rfl).trans (by show BinOp.add.apply .W64 (g' 22) (BinOp.mul.apply .W64 (g' 22) _) = _; rw [e22]; rfl), (rg (r := .rdi) (v := .var 182) rfl).trans e2,
      (rg (r := .r12) (v := .var 24) rfl).trans (x1 24 (by decide)), (rg (r := .r14) (v := .var 25) rfl).trans (x1 25 (by decide)), trivial⟩ ⟨w160, trivial⟩ (fun _ h ↦ by cases h) trivial
    ⟨(rowPtr q (N / 4)).trans ((BitVec.add_zero _).symm.trans (congrArg (· + BitVec.ofInt 64 0) (base_at (i := 0) hrs3 rfl).symm)), trivial⟩
    (fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      have hv := c2'.m.vregs .mm0 [.var 180, .var 181] rfl
      intro j hj
      refine (hv j hj).trans ?_
      have : j < 8 := by have hj : 64 * j < 512 := hj; omega
      interval_cases j
      exacts [e0, e1, rfl, rfl, rfl, rfl, rfl, rfl]) (fun _ h ↦ by cases h) (.inr ⟨hqb, fun h ↦ hnd.1 (List.mem_append_right _ h)⟩)
    (fun w hw p hp b n hb z hz ↦ by rw [List.mem_singleton.mp hw] at hp; rw [List.mem_singleton.mp hp, hrs3] at hb; cases hb; exact inq z hz) hs2 ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
  obtain ⟨Q3, sm3⟩ := hlv3 rfl
  obtain ⟨-, f3, q3, r3, -, z3⟩ := G3.live rfl
  have hw3 : ∀ j < 3, Runtime.WordAt st3.data.dmem (off q (24 * (N / 4)) + BitVec.ofNat 64 (8 * j)) 8 (lwk j pv).toNat := fun j hj ↦ by
    interval_cases j
    · exact mem_of_allOf z3 (a := (1, 0, .var 30)) (.head _) _ 24 (by rw [hrs3]; rfl)
    · exact mem_of_allOf z3 (a := (1, 8, .var 31)) (.tail _ (.head _)) _ 24 (by rw [hrs3]; rfl)
    · exact mem_of_allOf z3 (a := (1, 16, .var 32)) (.tail _ (.tail _ (.head _))) _ 24 (by rw [hrs3]; rfl)
  have olds : ∀ b ∈ (q, 24 * capOf N) :: (lvOwn g.D P lv ++ restO B g u), ∀ z, InRange b.1 b.2 z → st2.data.dmem.get? z = st.data.dmem.get? z := fun b hb z hz ↦ (c2'.same z (Q1.kept.own_stk H hb hz)).trans (so1 b hb z hz)
  have hfr : ∀ {o v : Nat}, clear [] o = true → o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st3.data o v := fun h1 h2 h3 ↦ f3.word h1 h2 (c2'.frame.word h1 h2 (f1.word h1 h2 h3))
  have hrl : (rowsOf (xs i)).length = N / 4 := by rw [length_rowsOf, hN]
  refine cont st3 ⟨G3.stop _ rfl, by rw [hN]; exact Q3, r.lev.keep fun b hb z hz ↦ ?_, r.q8, ?_, by rw [hN]; exact r3.1, r3.2.1, hfr rfl (by decide) r.w96, hfr rfl (by decide) r.w160, hfr rfl (by decide) r.w224⟩ hs3
  · have hbm : b ∈ (q, 24 * capOf N) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_of_mem _ (List.mem_append_left _ hb)
    exact (sm3 z (Q2.kept.own_stk H hbm hz) fun _ hx ↦ hnd.1 (own_eq Q2.kept hbm hqb hz hx ▸ List.mem_append_left _ hb)).trans (olds b hbm z hz)
  · rw [hnext]
    refine esAt_of_words (by rw [List.length_append, hrl, List.length_singleton]; unfold NoWrap; omega) fun e he m hm ↦ ?_
    rw [List.length_append, hrl, List.length_singleton] at he
    by_cases h : e < N / 4
    · have h1 := esAt_words r.rows (e := e) (m := m) (by rw [hrl]; exact h) hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hrl]; exact h), ← List.getD_eq_getElem?_getD]
      refine h1.of_agree fun z hz ↦ ?_
      have hin : InRange q (24 * capOf N) (q + BitVec.ofNat 64 (24 * e + 8 * m) + BitVec.ofNat 64 z) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by omega)
      refine (q3 _ (Q2.kept.own_stk H hqb hin) fun p hp b n hb hx ↦ ?_).trans (olds _ hqb _ hin)
      rw [List.mem_singleton.mp hp, hrs3] at hb
      cases hb
      rw [List.mem_singleton.mp hp] at hx
      have ea : (off q (24 * (N / 4))).toNat = q.toNat + 24 * (N / 4) := toNat_add_ofNat _ _ (by omega)
      have eb : (q + BitVec.ofNat 64 (24 * e + 8 * m) + BitVec.ofNat 64 z).toNat = q.toNat + (24 * e + 8 * m + z) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact toNat_add_ofNat _ _ (by omega)
      simp only [ea, eb] at hx
      omega
    · obtain rfl : e = N / 4 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hrl]), hrl, Nat.sub_self]
      have := hw3 m hm
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      exact this

end

end


end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.last_row
#guard_axioms ProverAsm.Bus.X64.Products.Build.root_row
