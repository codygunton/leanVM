module

public import ProverAsm.Bus.X64.Fams.Msg.Pair
public import ProverAsm.Bus.X64.Fams.Msg.End.W1
public import ProverAsm.Bus.X64.Fams.Msg.End.W2
public import ProverAsm.Bus.X64.Fams.Msg.End.W3
public import ProverAsm.Bus.X64.Rms.BlockNext

/-!
# `fold_and_message_scalar`'s task: a block's end

As `round_message_scalar`'s (`Rms.e715_step` … `Rms.c875_step`): at the block's end (`e1034`) the
code checks the block against `hi`'s length (a panic otherwise), reduces the block's sums and reads
`hi[block]` (`x1121`, region 17), multiplies the sums by it (`c1153`, `c1194`) and adds them to the
run's sums. Then the next block (`k459`), or the run's sums added to the totals: the next run
(`r427`, its flag set) or the final store (`f1243`). `QX4`: the run's invariant with its run `j'`,
totals `T` and run's sums `Sr` named (`RunC`), and the facts over `Rms.endA 17` of `hi[block]`, the
block's sums, `Sr` and `T`; `Rms.rs_next`, `Rms.qf_next`, `Rms.qf_tot` and `Rms.msg_block` carry
them past the block.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_low edgeOk2_low flag)
open ProverAsm.Bus.X64.Coarsen (ult64)
open ProverAsm.Bus.X64.Rms (RB σE σE_keys keeps keeps_eval keeps_sub lkAll lkAll_eval QF RS Fh0 sumAt BlkW
  ItR PastJ advN advS advS_eval termR fR openSum openSum_stop endA endAN endArith_ok xsD_one Fx802 Fk142e Ftot
  runNext rs_next qf_next qf_tot msg_block runSumAt totAt flag_trunc32 totG)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- **A run in the blocks' loop** from the block at `p`, its run `j'`, totals `T` and run's sums `S`
named (`RunF` but its totals' and run's sums' words, as `Rms.RunCore`). -/
structure RunC [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p j' : Nat) (T S : Msg) (g : Nat → BitVec 64) : Prop where
  lf : LF identityPairs eq m0 g
  fst : 16 * index ≤ p
  pe : p < (g 42).toNat
  eW : (g 42).toNat ≤ (g 32).toNat
  it : (g 42).toNat < (g 32).toNat →
    ItR identityPairs (pairsP m0) (advN (g 43) (g 48) (g 37)) 1 (g 38) j' ∧ PastJ identityPairs (g 42).toNat j'
  msg : rmsWindow 16 pairs identityPairs eq V index =
    add4 (add4 T (add4 S (eq.sumFrom (g 42).toNat (termR V) ((g 42).toNat - p) p)))
      (openSum (g 32).toNat (fR eq V) (g 42).toNat (identityPairs.drop j'))

/-- **The block's end** from `p0` to `e`, with the facts `F`: `hi[block]` (region 17, ghost 105). -/
def QX4 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p0 e j' : Nat) (T Sr : Msg) (F : List (Nat × Fact RB))
    (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  RunC pairs identityPairs eq V index m0 p0 j' T Sr g ∧ BlkW 52 eq p0 g ∧ (g 52).toNat = e ∧
    p0 / 2 ^ eq.loBits < eq.hi.size ∧ g 105 = eqHi m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits)) ∧
    FactsHold (endA 17 eq V p0 e T Sr) F g

/-- The block's end's cuts' regions: the base ones, `hi[block]`. -/
abbrev endRs : List (Nat × Nat) := baseRs 712 ++ [(105, 24)]

theorem x1121_kinds : kindsOk x1121 (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem p1358_kinds : kindsOk p1358 (ksL 712) 17 = true := by decide +kernel

theorem runFG_lt : ∀ j ∈ runFG, j < 200 := by decide

/-- `r427`'s flag: a byte merged with `1`, truncated to 32 bits. -/
theorem flag_merge1 (x : BitVec 64) :
    flag (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))) % 2 = 1 := by
  rw [flag_trunc32]
  unfold flag
  simp only [BinOp.apply, low, BitVec.replaceLow, BitVec.toNat_setWidth]
  change (BitVec.toNat ((x.drop 8 : BitVec 56) ++ ((1#64).setWidth 8 : BitVec 8))) % 2 ^ 64 % 256 % 2 = 1
  have h1 : ((1#64).setWidth 8 : BitVec 8).toNat = 1 := by decide
  rw [BitVec.toNat_append, h1, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 8), Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]
  omega

end

/-! ## The invariants -/

public section
variable [Kraken.Labels] {pairs : Nat} {identityPairs : List (Nat × Nat)} {eq : SplitEq} {V : Array E}
  {index : Nat} {m0 : MachineData} {g g' : Nat → BitVec 64} {d : MachineData}

theorem RunF.core {p : Nat} (hR : RunF pairs identityPairs eq V index m0 p g d) :
    ∃ j' T S, RunC pairs identityPairs eq V index m0 p j' T S g ∧ QF T g d ∧ RS S g := by
  obtain ⟨hL, hf, pe, eW, j', T, S, hit, hmsg, hT, hS⟩ := hR
  exact ⟨j', T, S, ⟨hL, hf, pe, eW, hit, hmsg⟩, hT, hS⟩

theorem RunC.congr {p j' : Nat} {T S : Msg} (h : ∀ j ∈ runFG, g' j = g j)
    (hC : RunC pairs identityPairs eq V index m0 p j' T S g) : RunC pairs identityPairs eq V index m0 p j' T S g' := by
  obtain ⟨hL, hf, pe, eW, hit, hmsg⟩ := hC
  have e42 := h 42 (by decide)
  have e32 := h 32 (by decide)
  refine ⟨hL.congr h, hf, by rw [e42]; exact pe, by rw [e42, e32]; exact eW, ?_, by rw [e42, e32]; exact hmsg⟩
  rw [e42, e32, h 43 (by decide), h 48 (by decide), h 37 (by decide), h 38 (by decide)]
  exact hit

end

/-! ## `hi[block]` -/

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- `hi[block]`'s address, as the code computes it. -/
theorem hiAt4_val [Kraken.Labels] {env : Env} {p0 : Nat} (h40 : env.vars 40 = eqHi m0)
    (h45 : (env.vars 45).toNat = p0 / 2 ^ eq.loBits) :
    hiAt.eval env = eqHi m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits)) :=
  ProverAsm.Bus.X64.Rms.hiAt_val h40 h45

/-- **The block's end's aliases**: the task's, `hi[block]` at `hiAt`. -/
theorem hi_al {B : Cut2} (hBr : B.rs = endRs) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (h60 : g 60 = objA m0 1)
    (hL : LF identityPairs eq m0 g) {p0 : Nat} (h45 : (g 45).toNat = p0 / 2 ^ eq.loBits)
    (h105 : g 105 = eqHi m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits))) :
    ∀ q ∈ taskAl ++ [(hiAt, 17, (0 : Int))],
      q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact task_alias (by rw [hBr]; rfl) hB h60 q hq
  simp only [List.mem_singleton] at hq
  subst hq
  show hiAt.eval _ = _ + BitVec.ofInt 64 0
  rw [ProverAsm.Bus.X64.Rms.base_of (j := 105) (n := 24) (by rw [hBr]; rfl), h105,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact hiAt4_val hL.hiP h45

/-- **`hi[block]`'s limbs**, loaded from region 17 of a block's end's cut. -/
theorem hi_loads (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} (hAr : A.rs = endRs) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {V : Array E}
    {p0 e : Nat} {T Sr : Msg} (hb : p0 / 2 ^ eq.loBits < eq.hi.size)
    (h105 : g 105 = eqHi m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits))) :
    ∀ rg o q, (endA 17 eq V p0 e T Sr).load rg o = some q →
      (A.envAt k g d).load rg o 8 = lwk q.2.1 ((endA 17 eq V p0 e T Sr).val q.1 q.2.2) := by
  intro rg o q h
  simp only [endA, ProverAsm.Bus.X64.Rms.endArith] at h
  split at h
  · rename_i hc
    obtain ⟨rfl, ho, h8⟩ := hc
    cases h
    have hi := eq_bufs hpre
    have := es_load (k := k) hpre hS (A := A) hB hi.2.2.1 (by simpa using hi.2.2.2) (i := p0 / 2 ^ eq.loBits)
      (by simpa using hb) (rg := 17) (o := 0)
      (by rw [ProverAsm.Bus.X64.Rms.base_of (j := 105) (n := 24) (by rw [hAr]; rfl), h105,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) (j := o / 8) (by omega)
    rw [show 0 + 8 * (o / 8) = o by omega] at this
    rw [this]
    show _ = lwk (o / 8) (eq.hi.getD (p0 / 2 ^ eq.loBits) 0)
    simp [Array.getD, hb]
  · cases h

end

/-! ## The block's end's steps -/

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- **The block's end**: `hi`'s length checked (a panic otherwise), the block's sums reduced,
`hi[block]` read. -/
theorem e1034_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (V : Array E) {p0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 e1034
      (QE4 pairs identityPairs eq V index m0 p0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g' j' T Sr,
      AtM pairs rows identity values r identityPairs eq dst index S k m0 x1121
        (QX4 pairs identityPairs eq V index m0 p0 (g 52).toNat j' T Sr Fx802) g' st' ∧ g' 42 = g 42) st := by
  obtain ⟨hB, tq, mq, hR, hW, hacc⟩ := hA.p
  have hfx := hA.fixed
  obtain ⟨j', T, Sr, hC, hT, hSr⟩ := hR.core
  have hL := hC.lf
  let env := e1034.envAt k g st.data
  refine At2.walk hp hA (cuts := [x1121.i, p1358.i]) (jt := jumpTargets) we0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block past `hi`'s length: the panic
    exact (p1358_step hp (fstep hpre hS hA (fun h => h.1) (A := e1034) (B := p1358) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc edgeE0p (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok f1034_p).1 (by decide) (fOk.ok f1034_p).2 (ksL 712) p1358_kinds rfl
      (fun j b len hj h => absurd (no_new (B := p1358) rfl hj h) id) (fun _ q hq => by cases hq)
      (fun q hq => by cases hq) (Q' := fun _ _ => True) trivial)).mono fun _ h => .inl h
  · have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 45) (g 57)) = false at c
    rw [ult64, hW.blk, hL.hiN] at c
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c
    have ht := t1034_x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    set σ := σE we0.S1 x1121 17 150
    have kv : ∀ j ∈ loopG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hk hj]; rfl
    have hrun : ∀ j ∈ runFG, gOf σ env j = g j := fun j hj =>
      (runFG_end j hj).elim (fun h => by rw [h, gOf_low (edgeOk2_low edgeE0) (show 3 < 18 by decide)]; rfl) (kv j)
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := e1034) rfl hA.wf hfx hB.g22 hm edgeE0
      (keeps_sub hk (by decide)) tq mq
    have hi := eq_bufs hpre
    have g105 : gOf σ env 105 = eqHi m0 + BitVec.ofNat 64 (24 * (p0 / 2 ^ eq.loBits)) := by
      rw [lkAll_eval hl (j := 105) (T := hiAt) (by simp)]
      exact hiAt4_val hL.hiP hW.blk
    have hred := ProverAsm.Bus.X64.Rms.redOk_lanes (env := env) hacc redE0
    refine .done _ (.inr ⟨_, j', T, Sr, fstep hpre hS hA (fun h => h.1) (A := e1034) (B := x1121) (locA := 712)
      (locB := 712) rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc edgeE0 (List.append_nil _).symm
      (fun _ ⟨_, hq, _⟩ => nomatch hq) (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712 ++ [.rd]) x1121_kinds rfl
      (fun j b len hj h => ?_)
      (fun hB' => hi_al rfl hB' tq'.2.2 (hL.congr hrun) (by rw [kv 45 (by decide)]; exact hW.blk) g105)
      (fun q hq => by cases hq)
      ⟨tq', mq', hC.congr hrun, hW.congr (by decide) kv, by rw [kv 52 (by decide)], c, g105, ?_⟩,
      kv 42 (by decide)⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := x1121) rfl hj h
      rw [g105]
      exact ⟨es_inK hi.2.2.1 (by simpa using hi.2.2.2) (by simpa using c), by decide⟩
    -- the facts: the block's sums reduced, the run's sums, the totals
    intro q hq
    simp only [Fx802, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · show gOf σ env a.1 = xsD _ (lims _ [RB.s a.2.1] a.2.2 0)
      rw [xsD_one, hred a ha]; rfl
    · show gOf σ env a.1 = xsD _ (lims _ [RB.t a.2.1] a.2.2 0)
      rw [xsD_one, hrun a.1 (runSumAt_runFG a ha), hSr a ha]
      rfl
    · show gOf σ env a.1 = xsD _ (lims _ [RB.u a.2.1] a.2.2 0)
      rw [xsD_one, hrun a.1 (totAt_runFG a ha), hT a ha]
      rfl

/-- **A step of the block's end's products**: a walk from `A` with one leaf at `B`, its edge and facts
checked. -/
theorem xstep (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {A B : Cut2} (hAr : A.rs = endRs) (hBr : B.rs = endRs) (hAd : A.dirty = dirtyM)
    (hBd : B.dirty = dirtyM) (hBal : B.aliases = (.ptr 7 (-8), 8, 0) :: envAl ++ (taskAl ++ [(hiAt, 17, 0)]))
    (hBb : B.bounds = alignB ++ []) {F F' : List (Nat × Fact RB)} {lf : Leaf} {fresh : Nat} (hfresh : 200 ≤ fresh)
    (hw : run code jumpTargets [B.i] A.i A.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σE lf.S B 18 fresh) A B 18 lf.S limM = true)
    (hf : factsOk EX (σE lf.S B 18 fresh) F F' (fun _ _ _ => []) = true)
    {V : Array E} {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 A
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr F) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 B
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr F') g' st' ∧ g' 42 = g 42) st := by
  obtain ⟨hB, tq, mq, hC, hW, h52, hb, h105, hF⟩ := hA.p
  have hfx := hA.fixed
  have hA17 : A.rs.take 17 = baseRs 712 := by rw [hAr]; rfl
  have hB17 : B.rs.take 17 = baseRs 712 := by rw [hBr]; rfl
  refine At2.walk hp hA hw ⟨by show Stop.RetOk _ _ lf.stop; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  set σ := σE lf.S B 18 fresh
  set env := A.envAt k g st.data
  have hn : ∀ j < 200, σ.lookup j = none := fun j hj =>
    lookup_none_of_keys (fun q hq => le_trans hfresh (σE_keys (by rw [hBr]; rfl) q hq)) hj
  have low : ∀ j < 200, gOf σ env j = g j := fun j hj => by rw [gOf_none (hn j hj)]; rfl
  have hk4 : keeps σ [22, 32, 33, 60] = true := by
    simp only [ProverAsm.Bus.X64.Rms.keeps, List.all_cons, List.all_nil, hn 22 (by decide), hn 32 (by decide), hn 33 (by decide),
      hn 60 (by decide)]; rfl
  obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS hA17 hA.wf hfx hB.g22 hm hok hk4 tq mq
  have hrun : ∀ j ∈ runFG, gOf σ env j = g j := fun j hj => low j (runFG_lt j hj)
  have h45 : (gOf σ env 45).toNat = p0 / 2 ^ eq.loBits := by rw [low 45 (by decide)]; exact hW.blk
  have g105 : gOf σ env 105 = _ := (low 105 (by decide)).trans h105
  refine .done _ ⟨_, fstepF hpre hS hA (fun h => h.1) hA17 hB17 hBal hBb hm hpc hok (List.append_nil _).symm
    (fun _ ⟨_, hq, _⟩ => nomatch hq)
    (List.all_eq_true.mpr fun j hj => by rw [hn _ (by simp at hj; omega)]; rfl) (by decide)
    (cov_base hA17 hB17 hAd hBd (hn 17 (by decide)) (hn 22 (by decide))) (fresh2_none (by rw [hBr]; rfl))
    (fun hB' => hi_al hBr hB' tq'.2.2 (hC.lf.congr hrun) h45 g105) (fun q hq => by cases hq)
    ⟨tq', mq', hC.congr hrun, hW.congr (L := List.range 200) (fun j hj => List.mem_range.mpr (by simp at hj; omega))
      (fun j hj => low j (List.mem_range.mp hj)), by rw [low 52 (by decide)]; exact h52, hb, g105,
      factsOk_inv (endArith_ok 17 _ _ _ _) (R := endA 17 eq V p0 e T Sr) hf hF
        (hi_loads hpre (by omega) hAr hB hb h105)⟩, low 42 (by decide)⟩

/-- **`hi[block]` read**: the first half of the products. -/
theorem x1121_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {V : Array E} {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 x1121
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr Fx802) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 c1153
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr Fc1153) g' st' ∧ g' 42 = g 42) st :=
  xstep hp hpre hS rfl rfl rfl rfl rfl rfl (by decide) we1 rfl edgeE1 factsE1 hA

/-- **The second half of the products.** -/
theorem c1153_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {V : Array E} {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 c1153
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr Fc1153) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 c1194
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr Fc1194) g' st' ∧ g' 42 = g 42) st :=
  xstep hp hpre hS rfl rfl rfl rfl rfl rfl (by decide) we2 rfl edgeE2 factsE2 hA

/-- Where a block's end goes: the next block, past the block's start; the next run, past it; the
final store. -/
@[expose] def BNext4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (V : Array E) (p0 : Nat) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g, (AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq V index m0) g st ∧ p0 < (g 54).toNat ∧ g 42 = g0 42) ∨
    (∃ j, AtM pairs rows identity values r identityPairs eq dst index S k m0 r427
      (fun g d => QR4 pairs identityPairs eq V index m0 j g d) g st ∧ p0 < (g 102).toNat) ∨
    AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
      (QE (rmsWindow 16 pairs identityPairs eq V index) m0) g st

/-- **Past a block's end**: the next block, the next run, or the final store. -/
theorem c1194_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {V : Array E} {p0 e j' : Nat} {T Sr : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 c1194
      (QX4 pairs identityPairs eq V index m0 p0 e j' T Sr Fc1194) g st) :
    Eventually (step1 Host.exe) (BNext4 pairs rows identity values r identityPairs eq dst index S k m0 V p0 g) st := by
  obtain ⟨hB, tq, mq, hC, hW, h52, hb, h105, hF⟩ := hA.p
  have hfx := hA.fixed
  have hL := hC.lf
  have hpe := hC.pe
  have he : e = eq.blockEnd (g 42).toNat p0 := h52 ▸ hW.bend
  have hmsg := msg_block (values := V) hpe hC.msg
  rw [← he] at hmsg
  have hnx := hW.nxt
  let env := c1194.envAt k g st.data
  have hld := hi_loads (k := k) (V := V) (e := e) (T := T) (Sr := Sr) hpre (by omega) (A := c1194) rfl hB hb h105
  have h3 : ∀ {σ : List (Nat × Sym)} {Sy : SState} {B : Cut2}, edgeOk2 σ c1194 B 17 Sy limM = true →
      gOf σ env 3 = g 3 := fun hok => by rw [gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]; rfl
  refine At2.walk hp hA (cuts := [k459.i, r427.i, f1243.i]) (jt := jumpTargets) we3 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block ended before the run's end: the next block
    have c := hc.1
    beta_reduce at c
    change CmpOp.apply .ult .W64 (g 44) (g 42) = true at c
    rw [ult64] at c
    have c' : (g 44).toNat < (g 42).toNat := of_decide_eq_true c
    have he44 : e = (g 44).toNat := by rw [he, SplitEq.blockEnd, hnx]; rw [hnx] at c'; omega
    have ht := t1194_k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    set σ := σE we3.S0 k459 17 34
    have kv : ∀ j ∈ lfG ++ runKG ++ totG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hk hj]; rfl
    have g54 : (gOf σ env 54).toNat = e := by
      rw [lkAll_eval hl (j := 54) (T := .var 52) (by simp)]; exact h52
    have g42 : gOf σ env 42 = g 42 := kv 42 (by decide)
    have hF' : FactsHold (endAN eq V p0 e T Sr) Fk142e (gOf σ env) :=
      factsOk_inv (endArith_ok 17 _ _ _ _) (R := endA 17 eq V p0 e T Sr) factsE3k hF hld
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := c1194) rfl hA.wf hfx hB.g22 hm edgeE3k
      (keeps_sub hk (by decide)) tq mq
    have hlt : p0 < e := he ▸ eq.lt_blockEnd hpe
    refine .done _ ⟨_, .inl ⟨fstep hpre hS hA (fun h => h.1) (A := c1194) (B := k459) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc edgeE3k (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712) k459_kinds rfl
      (fun j b len hj h => absurd (no_new (B := k459) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq)
      ⟨tq', mq', lf_keep hL rfl (keeps_sub hk (by decide)) (h3 edgeE3k), by rw [g54]; have := hC.fst; omega,
        by rw [g54, g42]; omega, by rw [g42, kv 32 (by decide)]; exact hC.eW,
        j', T, runNext eq V p0 e Sr, ?_, by rw [g42, g54, kv 32 (by decide)]; exact hmsg, qf_next hF', rs_next hF'⟩,
      by rw [g54]; exact hlt, g42⟩⟩
    rw [g42, kv 32 (by decide), kv 43 (by decide), kv 48 (by decide), kv 37 (by decide), kv 38 (by decide)]
    exact hC.it
  · -- the run ended at the task's last pair: the final store
    have c1 := hc.1
    beta_reduce at c1
    change (!CmpOp.apply .ult .W64 (g 42) (g 32)) = true at c1
    rw [ult64] at c1
    have c1' : (g 32).toNat ≤ (g 42).toNat := by simpa using c1
    have c2 := hc.2.1
    beta_reduce at c2
    change CmpOp.apply .ult .W64 (g 44) (g 42) = false at c2
    rw [ult64, hnx] at c2
    have c2' := of_decide_eq_false c2
    have hee : e = (g 42).toNat := by rw [he, SplitEq.blockEnd]; omega
    have h0 : eq.sumFrom (g 42).toNat (termR V) ((g 42).toNat - e) e = 0 := by
      rw [hee]; exact eq.sumFrom_self _ _
    rw [h0, openSum_stop c1'] at hmsg
    have ht := t1194_f
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    have hF' : FactsHold (endAN eq V p0 e T Sr) Ftot (gOf (σE we3.S1 f1243 17 34) env) :=
      factsOk_inv (endArith_ok 17 _ _ _ _) (R := endA 17 eq V p0 e T Sr) factsE3f hF hld
    refine .done _ ⟨_, .inr (.inr (to1243 hpre hS hA rfl hm hpc edgeE3f hl hk hf ?_))⟩
    rw [hmsg]
    simpa only [add4_eq, add_zero] using qf_tot hF'
  · -- the next run
    have c1 := hc.1
    beta_reduce at c1
    change (!CmpOp.apply .ult .W64 (g 42) (g 32)) = false at c1
    rw [ult64] at c1
    have c1' : (g 42).toNat < (g 32).toNat := by simpa using c1
    have c2 := hc.2.1
    beta_reduce at c2
    change CmpOp.apply .ult .W64 (g 44) (g 42) = false at c2
    rw [ult64, hnx] at c2
    have c2' := of_decide_eq_false c2
    have hee : e = (g 42).toNat := by rw [he, SplitEq.blockEnd]; omega
    have h0 : eq.sumFrom (g 42).toNat (termR V) ((g 42).toNat - e) e = 0 := by
      rw [hee]; exact eq.sumFrom_self _ _
    rw [h0] at hmsg
    have ht := t1194_r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    set σ := σE we3.S1 r427 17 34
    have kv : ∀ j ∈ lfG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hk hj]; rfl
    have g102 : gOf σ env 102 = g 42 := by rw [lkAll_eval hl (j := 102) (T := .var 42) (by simp)]; rfl
    have g103 : gOf σ env 103 = g 38 := by rw [lkAll_eval hl (j := 103) (T := .var 38) (by simp)]; rfl
    have g100 : gOf σ env 100 = advN (g 43) (g 48) (g 37) := by
      rw [lkAll_eval hl (j := 100) (T := advS (.var 43) (.var 48) (.var 37)) (by simp), advS_eval]; rfl
    have g101 : flag (gOf σ env 101) % 2 = 1 := by
      rw [lkAll_eval hl (j := 101) (T := .un .trunc .W32 (.bin .merge .W8 (.var 304) (.lit 1))) (by simp)]
      exact flag_merge1 _
    have hF' : FactsHold (endAN eq V p0 e T Sr) Ftot (gOf σ env) :=
      factsOk_inv (endArith_ok 17 _ _ _ _) (R := endA 17 eq V p0 e T Sr) factsE3r hF hld
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := c1194) rfl hA.wf hfx hB.g22 hm edgeE3r
      (keeps_sub hk (by decide)) tq mq
    obtain ⟨hit, hpast⟩ := hC.it c1'
    refine .done _ ⟨_, .inr (.inl ⟨j', fstep hpre hS hA (fun h => h.1) (A := c1194) (B := r427) (locA := 712)
      (locB := 712) rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc edgeE3r (List.append_nil _).symm
      (fun _ ⟨_, hq, _⟩ => nomatch hq) (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712) r427_kinds rfl
      (fun j b len hj h => absurd (no_new (B := r427) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq)
      ⟨tq', mq', lf_keep hL rfl hk (h3 edgeE3r), by rw [g102]; have := hC.fst; omega,
        by rw [g102, kv 32 (by decide)]; exact c1', add4 T (runNext eq V p0 e Sr),
        by rw [g100, g101, g103]; exact hit, by rw [g102]; exact hpast, ?_, qf_tot hF'⟩,
      by rw [g102]; exact hpe⟩)⟩
    rw [g102, kv 32 (by decide), hmsg]
    simp only [add4_eq, add_zero]

end

end ProverAsm.Bus.X64.Fams
