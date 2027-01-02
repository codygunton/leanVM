module

public import ProverAsm.Bus.X64.Fams.Msg.Runs
public import ProverAsm.Bus.X64.Rms.RunStep

/-!
# `fold_and_message_scalar`'s task: the runs' head and the peeked run

`round_message_scalar`'s runs' loop (`Rms.r103_step`, `Rms.q116_step`) over the identity pairs' runs:
the runs' head `r427` takes the next run (`Rms.peekV` with the runs' end in ghost 56); none left, the
rest of the task's pairs is one open run (to the blocks' head `k459`); else run `j`, read at `q440`
(`Q440`): covered from the position, its pairs skipped (back to `r427`, or the final store at the
task's last pair); a gap before it, the open run up to its start (to `k459`, the run peeked).

`RunF p`: what the blocks' loop keeps of a run from the block at `p`, as `Rms.RunInv`: the loops'
words, the run's end (ghost 42), the iterator after the run (`Rms.advN`, the run peeked at 38), the
message the totals `T` plus the run's sums `S` plus the rest of the run's `SplitEq::sum` from `p` plus
the open runs after it.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup gOf_low edgeOk2_low endsL flag flag_lit)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64 shl4_toNat)
open ProverAsm.Bus.X64.Rms (σE keeps keeps_eval keeps_sub totG run0 lkAll lkAll_eval ItR PastJ QF QF_zero fR termR RS
  rs_zero qf_keep advN peekV peekS doneS peekS_eval doneS_eval advS_eval peek_run adv_run run_ne
  sorted_drop drop_cons pastJ_next pastJ_gap toNat_ofNat_lt Past openSum openSum_in openSum_gap openSum_stop
  openSum_nil)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- **The peeked run `j`**, read at `q440` (region 17, ghost 104). -/
def Q440 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF identityPairs eq m0 g ∧ 16 * index ≤ (g 102).toNat ∧ (g 102).toNat < (g 32).toNat ∧
    ∃ T, j < identityPairs.length ∧ g 104 = pairsP m0 + BitVec.ofNat 64 (16 * j) ∧
      (flag (g 43) % 2 = 0 → g 100 = pairsP m0 + BitVec.ofNat 64 (16 * j)) ∧
      (flag (g 43) % 2 = 1 → g 100 = pairsP m0 + BitVec.ofNat 64 (16 * (j + 1))) ∧
      g 48 = (if g 100 = g 56 then 1#64 else 0#64) ∧ PastJ identityPairs (g 102).toNat j ∧
      rmsWindow 16 pairs identityPairs eq V index =
        add4 T (openSum (g 32).toNat (fR eq V) (g 102).toNat (identityPairs.drop j)) ∧ QF T g d

/-- **A run in the blocks' loop**, from the block at `p`. -/
structure RunF [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  lf : LF identityPairs eq m0 g
  fst : 16 * index ≤ p
  pe : p < (g 42).toNat
  eW : (g 42).toNat ≤ (g 32).toNat
  cont : ∃ j' T S, ((g 42).toNat < (g 32).toNat →
      ItR identityPairs (pairsP m0) (advN (g 43) (g 48) (g 37)) 1 (g 38) j' ∧
        PastJ identityPairs (g 42).toNat j') ∧
    rmsWindow 16 pairs identityPairs eq V index =
      add4 (add4 T (add4 S (eq.sumFrom (g 42).toNat (termR V) ((g 42).toNat - p) p)))
        (openSum (g 32).toNat (fR eq V) (g 42).toNat (identityPairs.drop j')) ∧
    QF T g d ∧ RS S g

/-- The blocks' head: the block at the pair in R13 (ghost 54). -/
def QK4 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunF pairs identityPairs eq V index m0 (g 54).toNat g d

theorem q440_kinds : kindsOk q440 (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem k459_kinds : kindsOk k459 (ksL 712) 17 = true := by decide +kernel

end

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

omit [Host] in
/-- The loops' words kept by an edge that keeps their ghosts. -/
theorem lf_keep [Kraken.Labels] {g : Nat → BitVec 64} (hL : LF identityPairs eq m0 g) {σ : List (Nat × Sym)}
    {env : Env} (hv : env.vars = g) (hk : keeps σ lfG = true) (h3 : gOf σ env 3 = g 3) :
    LF identityPairs eq m0 (gOf σ env) := by
  have kv : ∀ j ∈ lfG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hk hj, hv]
  obtain ⟨h56, h57, h51, h40, h46, h41, h47, h39, h53⟩ := hL
  exact ⟨by rw [kv 56 (by decide), h56], by rw [kv 57 (by decide), h57], by rw [kv 51 (by decide), h51],
    by rw [kv 40 (by decide), h40], by rw [kv 46 (by decide), h46], by rw [kv 41 (by decide), h41],
    by rw [kv 47 (by decide), kv 41 (by decide), h47], by rw [kv 39 (by decide), kv 22 (by decide), h3, h39],
    by rw [kv 53 (by decide), h3, h53]⟩

/-- The identity pairs' runs' buffer: not null, not wrapping. -/
theorem pairsP_facts (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) :
    pairsP m0 ≠ 0#64 ∧ (pairsP m0).toNat + 16 * identityPairs.length ≤ 2 ^ 64 := by
  obtain ⟨⟨-, -, -, -, -, -, h, -⟩, hR, -⟩ := env_pairs hpre
  have := hR.1.1
  unfold NoWrap at this
  exact ⟨h, by omega⟩

/-- Run `j`'s start and end, loaded from region 17 of a cut whose region 17 is run `j` (ghost `v`). -/
theorem run_loads (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {B : Cut2} {v : Nat} (hB17 : B.rs[17]? = some (v, 16)) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {j : Nat}
    (hj : j < identityPairs.length) (hv : g v = pairsP m0 + BitVec.ofNat 64 (16 * j)) :
    (B.envAt k g d).load 17 0 8 = BitVec.ofNat 64 identityPairs[j].1 ∧
      (B.envAt k g d).load 17 8 8 = BitVec.ofNat 64 identityPairs[j].2 ∧
      identityPairs[j].1 < 2 ^ 64 ∧ identityPairs[j].2 < 2 ^ 64 := by
  obtain ⟨-, hR, -⟩ := env_pairs hpre
  have hb : (B.envAt k g d).base 17 = pairsP m0 + BitVec.ofNat 64 (16 * j) := by
    have : (B.regions g)[17]? = some (g v, 16) := by rw [Cut.regions_get, hB17]; rfl
    rw [Env.base_eq (env := B.envAt k g d) this, hv]
  refine ⟨load_inp hpre hS hB rfl (a := off (pairsP m0) (16 * j)) ?_ (within_sub hR.2 (by omega))
    (hR.1.2 j hj).1, end_load hpre hS hB rfl hR hj hb, (hR.1.2 j hj).1.1, (hR.1.2 j hj).2.1⟩
  rw [hb, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **To the final store**: the totals the message, the output's word. -/
theorem to1243 (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 A P g st)
    (hAr : A.rs.take 17 = baseRs 712) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + f1243.i)) {σ : List (Nat × Sym)} (hok : edgeOk2 σ A f1243 17 Sy limM = true)
    (hl : lkAll σ [(106, .load 2 56 8)] = true) (hk : keeps σ lfG = true) (hf : fOk σ A f1243 = true)
    {M : Msg} (hM : QF M (gOf σ (A.envAt k g st.data)) st'.data) :
    AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243 (QE M m0) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hB, tq, mq, -⟩ := hA.p
  have hfx := hA.fixed
  let env := A.envAt k g st.data
  obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS hAr hA.wf hfx hB.g22 hm hok (keeps_sub hk (by decide)) tq mq
  have hf' : Fixed m0 48 (gOf σ env) := hfx.of_low fun j hj => by rw [gOf_low (edgeOk2_low hok) hj]; rfl
  have g106 : gOf σ env 106 = objA m0 7 := by
    rw [lkAll_eval hl (j := 106) (T := .load 2 56 8) (by simp)]
    exact out_load hpre (by omega) hAr hB hfx
  refine fstep hpre hS hA (fun h => h.1) (A := A) (B := f1243) (locA := 712) (locB := 712) hAr rfl
    ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
    (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712 ++ [.rd]) f1243_kinds rfl (fun j b len hj h => ?_)
    (fun hB' q hq => ?_) (fun q hq => by cases hq) ⟨tq', mq', hM, g106⟩
  · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := f1243) rfl hj h
    rw [g106]
    exact ⟨out_inK hpre, by decide⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact task_alias rfl hB' tq'.2.2 q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [out_load hpre (by omega) (A := f1243) rfl hB' hf', ProverAsm.Bus.X64.Rms.base_of (j := 106) (n := 8) rfl,
      g106, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- Where the runs' head at run `j` and the position `pos` goes. -/
@[expose] def Head4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (V : Array E) (pos j : Nat) (st : MachineState) : Prop :=
  ∃ g, (AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq V index m0) g st ∧ (g 54).toNat = pos) ∨
    (AtM pairs rows identity values r identityPairs eq dst index S k m0 q440
      (Q440 pairs identityPairs eq V index m0 j) g st ∧ (g 102).toNat = pos)

/-- **The runs' head**: no run left, the rest of the task's pairs one open run (to `k459`); else the
peeked run (`q440`). -/
theorem r427_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (V : Array E) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 r427
      (fun g d => QR4 pairs identityPairs eq V index m0 j g d) g st) :
    Eventually C.tr
      (Head4 pairs rows identity values r identityPairs eq dst index S k m0 V (g 102).toNat j) st := by
  obtain ⟨hB, tq, mq, hL, hfst, hpos, T, hit, hpast, hmsg, hT⟩ := hA.p
  have hfx := hA.fixed
  obtain ⟨hP0, hPn⟩ := pairsP_facts hpre
  have hpk := peek_run hP0 hPn hL.fin hit
  let env := r427.envAt k g st.data
  have hpos' : CmpOp.apply .ult .W64 (g 102) (g 32) = true := by rw [ult64]; simpa using hpos
  have hpkz : (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (peekV 56 g) (peekV 56 g)) (BitVec.ofNat 64 0)) =
      decide (peekV 56 g = 0#64) := by rw [and64, eq64]; rfl
  have h3 : ∀ {σ : List (Nat × Sym)} {Sy : SState} {B : Cut2}, edgeOk2 σ r427 B 17 Sy limM = true →
      gOf σ env 3 = g 3 := fun hok => by rw [gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]; rfl
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [r427.i, q440.i, k459.i, f1243.i]) (jt := jumpTargets) w427
    ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the task's last pair: excluded
    have c2 := hc.2.1
    beta_reduce at c2
    simp only [SBool.eval, Sym.eval] at c2
    change (!CmpOp.apply .ult .W64 (g 102) (g 32)) = true at c2
    rw [hpos'] at c2; cases c2
  · have c1 := hc.1
    beta_reduce at c1
    simp only [SBool.eval, Sym.eval] at c1
    change (!CmpOp.apply .ult .W64 (g 32) (g 32)) = false at c1
    rw [ult64] at c1; simp at c1
  · -- no run left: one open run to the task's last pair
    have c3 := hc.2.1
    beta_reduce at c3
    change SBool.eval _ (.cmp .eq .W64 (.bin .and .W64 (peekS 56) (peekS 56)) (.lit 0)) = true at c3
    simp only [SBool.eval, Sym.eval] at c3
    rw [show Sym.eval env (peekS 56) = peekV 56 g from peekS_eval 56, hpkz] at c3
    have hz : peekV 56 g = 0#64 := of_decide_eq_true c3
    have hjl : j = identityPairs.length := by
      rcases hpk with ⟨hl, hv⟩ | ⟨hl, -⟩
      · exact absurd (hv.symm.trans hz) (run_ne hP0 hPn hl)
      · exact hl
    have hok := e427_2
    have ht := t427_k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    have lv : ∀ (j : Nat) (T : Sym), (j, T) ∈ ([(54, .var 102), (42, .var 32), (37, .var 100), (38, peekS 56),
        (43, .var 101), (48, doneS 56)] ++ run0) → gOf (σE w427.S1 k459 17 34) env j = T.eval env :=
      fun _ _ h => lkAll_eval hl h
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := r427) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have g54 : (gOf (σE w427.S1 k459 17 34) env 54).toNat = (g 102).toNat := by
      rw [lv 54 (.var 102) (by simp)]; rfl
    have g42 : (gOf (σE w427.S1 k459 17 34) env 42).toNat = (g 32).toNat := by
      rw [lv 42 (.var 32) (by simp)]; rfl
    have g32 := keeps_eval (env := env) hk (j := 32) (by decide)
    refine .done _ ⟨_, .inl ⟨fstep hpre hS hA (fun h => h.1) (A := r427) (B := k459) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712) k459_kinds rfl
      (fun j b len hj h => absurd (no_new (B := k459) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq) ⟨tq', mq', ⟨lf_keep hL rfl (keeps_sub hk (by decide)) (h3 hok),
        by rw [g54]; exact hfst, by rw [g54, g42]; exact hpos, by rw [g42, g32]; rfl,
        ⟨j, T, 0, fun h => by rw [g42, g32] at h; exact absurd h (lt_irrefl _), ?_,
          qf_keep hT rfl (keeps_sub hk (by decide)),
          rs_zero fun j h1 h2 => by
            rw [lv j (.lit 0) (List.mem_append_right _ (List.mem_map.mpr
              ⟨j - 132, List.mem_range.mpr (by omega), by rw [show 132 + (j - 132) = j by omega]⟩))]
            rfl⟩⟩⟩, g54⟩⟩
    rw [hmsg, g42, g54, g32, show env.vars 32 = g 32 from rfl, openSum_stop le_rfl, hjl, List.drop_length,
      openSum_nil hpos]
    simp only [add4_eq, add_zero, zero_add, fR, SplitEq.sum]
  · -- run `j`: peeked
    have c3 := hc.1
    beta_reduce at c3
    change SBool.eval _ (.cmp .eq .W64 (.bin .and .W64 (peekS 56) (peekS 56)) (.lit 0)) = false at c3
    simp only [SBool.eval, Sym.eval] at c3
    rw [show Sym.eval env (peekS 56) = peekV 56 g from peekS_eval 56, hpkz] at c3
    have hnz : peekV 56 g ≠ 0#64 := of_decide_eq_false c3
    obtain ⟨hjl, hv⟩ : j < identityPairs.length ∧ peekV 56 g = pairsP m0 + BitVec.ofNat 64 (16 * j) := by
      rcases hpk with h | ⟨-, h⟩
      · exact h
      · exact absurd h hnz
    have hok := e427_3
    have ht := t427_q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    have kv : ∀ j ∈ [100, 102] ++ lfG ++ totG, gOf (σE w427.S2 q440 17 34) env j = g j :=
      fun j hj => by rw [keeps_eval hk hj]; rfl
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := r427) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have g104 : gOf (σE w427.S2 q440 17 34) env 104 = pairsP m0 + BitVec.ofNat 64 (16 * j) := by
      rw [lkAll_eval hl (j := 104) (T := peekS 56) (by simp), peekS_eval]; exact hv
    have g43 : gOf (σE w427.S2 q440 17 34) env 43 = g 101 := by
      rw [lkAll_eval hl (j := 43) (T := .var 101) (by simp)]; rfl
    obtain ⟨-, hR, -⟩ := env_pairs hpre
    refine .done _ ⟨_, .inr ⟨fstep hpre hS hA (fun h => h.1) (A := r427) (B := q440) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712 ++ [.rd]) q440_kinds rfl (fun j b len hj h => ?_)
      (fun hB' => task_alias rfl hB' tq'.2.2) (fun q hq => by cases hq)
      ⟨tq', mq', lf_keep hL rfl (keeps_sub hk (by decide)) (h3 hok), by rw [kv 102 (by decide)]; exact hfst,
        by rw [kv 102 (by decide), kv 32 (by decide)]; exact hpos,
        T, hjl, g104, ?_, ?_, ?_, by rw [kv 102 (by decide)]; exact hpast, ?_,
        qf_keep hT rfl (keeps_sub hk (by decide))⟩, by rw [kv 102 (by decide)]⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := q440) rfl hj h
      rw [g104]
      exact ⟨run_inK hR hjl, by decide⟩
    · rw [g43, kv 100 (by decide)]; exact hit.2.2.1
    · rw [g43, kv 100 (by decide)]
      intro h1
      rw [(hit.2.2.2 h1).1, Nat.min_eq_left (by omega)]
    · rw [lkAll_eval hl (j := 48) (T := doneS 56) (by simp), doneS_eval, kv 100 (by decide), kv 56 (by decide)]; rfl
    · rw [kv 102 (by decide), kv 32 (by decide)]; exact hmsg

/-- Where the peeked run `j` at the position `pos` goes. -/
@[expose] def Peeked4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (V : Array E) (pos j : Nat) (st : MachineState) : Prop :=
  ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 f1243
      (QE (rmsWindow 16 pairs identityPairs eq V index) m0) g st ∨
    (AtM pairs rows identity values r identityPairs eq dst index S k m0 r427
      (fun g d => QR4 pairs identityPairs eq V index m0 (j + 1) g d) g st ∧ pos ≤ (g 102).toNat) ∨
    (AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq V index m0) g st ∧ (g 54).toNat = pos)

/-- **The peeked run**: covered from the position, its pairs skipped (the runs' head, or the final
store at the task's last pair); else the open run up to its start (the blocks' loop). -/
theorem q440_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (V : Array E) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 q440
      (Q440 pairs identityPairs eq V index m0 j) g st) :
    Eventually C.tr
      (Peeked4 pairs rows identity values r identityPairs eq dst index S k m0 V (g 102).toNat j) st := by
  obtain ⟨hB, tq, mq, hL, hfst, hpos, T, hj, g104, c0, c1, g48, hpast, hmsg, hT⟩ := hA.p
  have hfx := hA.fixed
  obtain ⟨hP0, hPn⟩ := pairsP_facts hpre
  obtain ⟨eS, eE, hst, hen⟩ := run_loads (k := k) (B := q440) hpre (by omega) rfl hB hj g104
  have hs := hpre.2.2.2.2.2.1
  have hP : Past (g 102).toNat (identityPairs.drop j) := ⟨sorted_drop hs j, hpast⟩
  have hd := drop_cons hj
  let env := q440.envAt k g st.data
  have h3 : ∀ {σ : List (Nat × Sym)} {Sy : SState} {B : Cut2}, edgeOk2 σ q440 B 17 Sy limM = true →
      gOf σ env 3 = g 3 := fun hok => by rw [gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]; rfl
  have ecov : SBool.eval env (.or (.cmp .ult .W64 (.load 17 0 8) (.var 102))
      (.cmp .eq .W64 (.load 17 0 8) (.var 102))) = decide (identityPairs[j].1 ≤ (g 102).toNat) := by
    show (CmpOp.apply .ult .W64 (env.load 17 0 8) (g 102) || CmpOp.apply .eq .W64 (env.load 17 0 8) (g 102)) = _
    rw [ult64, eq64, eS, toNat_ofNat_lt hst]
    by_cases h : identityPairs[j].1 ≤ (g 102).toNat
    · rcases Nat.lt_or_ge identityPairs[j].1 (g 102).toNat with h' | h'
      · simp [h, h']
      · have : BitVec.ofNat 64 identityPairs[j].1 = g 102 :=
          BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt hst]; omega)
        simp [h, this]
    · have : BitVec.ofNat 64 identityPairs[j].1 ≠ g 102 := fun h' => h (by rw [← h', toNat_ofNat_lt hst])
      simp [h, show ¬identityPairs[j].1 < (g 102).toNat by omega, this]
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [r427.i, k459.i, f1243.i]) (jt := jumpTargets) w440
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- covered to the task's last pair: the final store
    have c2 := hc.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have hcov : identityPairs[j].1 ≤ (g 102).toNat := of_decide_eq_true c2
    have c1' := hc.1
    beta_reduce at c1'
    change (!CmpOp.apply .ult .W64 ((ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 8 8)).eval env) (g 32)) = true at c1'
    rw [ult64, ProverAsm.Bus.X64.Rms.minS_toNat] at c1'
    change (!decide (min (g 32).toNat (env.load 17 8 8).toNat < (g 32).toNat)) = true at c1'
    rw [eE, toNat_ofNat_lt hen] at c1'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c1'
    have hend : (g 32).toNat ≤ identityPairs[j].2 := by omega
    have ht := t440_f
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    have he : rmsWindow 16 pairs identityPairs eq V index = T := by
      rw [hmsg, hd, openSum_in (hd ▸ hP) hpos hcov, Nat.min_eq_right hend, openSum_stop le_rfl, add4_eq, add_zero]
    exact .done _ ⟨_, .inl (to1243 hpre hS hA rfl hm hpc e440_0 hl (keeps_sub hk (by decide)) hf
      (he ▸ qf_keep hT rfl (keeps_sub hk (by decide))))⟩
  · -- covered: the runs' head past the run
    have c2 := hc.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have hcov : identityPairs[j].1 ≤ (g 102).toNat := of_decide_eq_true c2
    have c1' := hc.1
    beta_reduce at c1'
    change (!CmpOp.apply .ult .W64 ((ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 8 8)).eval env) (g 32)) = false at c1'
    rw [ult64, ProverAsm.Bus.X64.Rms.minS_toNat] at c1'
    change (!decide (min (g 32).toNat (env.load 17 8 8).toNat < (g 32).toNat)) = false at c1'
    rw [eE, toNat_ofNat_lt hen] at c1'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1'
    have hend : identityPairs[j].2 < (g 32).toNat := by omega
    have hok := e440_1
    have ht := t440_r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := q440) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have g32 := keeps_eval (env := env) hk (j := 32) (by decide)
    have g102 : (gOf (σE w440.S0 r427 17 34) env 102).toNat = identityPairs[j].2 := by
      rw [lkAll_eval hl (j := 102) (T := ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 8 8)) (by simp), ProverAsm.Bus.X64.Rms.minS_toNat]
      change min (g 32).toNat (env.load 17 8 8).toNat = _
      rw [eE, toNat_ofNat_lt hen]; omega
    have g101 : flag (gOf (σE w440.S0 r427 17 34) env 101) % 2 = 0 := by
      rw [lkAll_eval hl (j := 101) (T := .lit 0) (by simp)]; rfl
    have g100 : gOf (σE w440.S0 r427 17 34) env 100 = pairsP m0 + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [lkAll_eval hl (j := 100) (T := ProverAsm.Bus.X64.Rms.advS (.var 43) (.var 48) (.var 100)) (by simp),
        advS_eval]
      exact adv_run hP0 hPn hL.fin hj c0 c1 g48
    refine .done _ ⟨_, .inr (.inl ⟨fstep hpre hS hA (fun h => h.1) (A := q440) (B := r427) (locA := 712)
      (locB := 712) rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm
      (fun _ ⟨_, hq, _⟩ => nomatch hq) (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712) r427_kinds rfl
      (fun j b len hj h => absurd (no_new (B := r427) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq)
      ⟨tq', mq', lf_keep hL rfl (keeps_sub hk (by decide)) (h3 hok),
        by rw [g102]; exact hfst.trans (hpast _ (by rw [hd]; exact List.mem_cons_self ..)), by rw [g102, g32]; exact hend, T,
        ⟨hj, by rw [g101]; decide, fun _ => g100, fun h => by rw [g101] at h; cases h⟩,
        by rw [g102]; exact pastJ_next hs hj le_rfl, ?_, qf_keep hT rfl (keeps_sub hk (by decide))⟩,
      by rw [g102]; exact hpast _ (by rw [hd]; exact List.mem_cons_self ..)⟩)⟩
    rw [hmsg, g102, g32, show env.vars 32 = g 32 from rfl, hd, openSum_in (hd ▸ hP) hpos hcov,
      Nat.min_eq_left hend.le]
  · -- excluded: a gap at the task's last pair
    have c2 := hc.2.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have c3 := hc.2.1
    beta_reduce at c3
    change (!CmpOp.apply .ult .W64 (g 102) ((ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 0 8)).eval env)) = true at c3
    rw [ult64, ProverAsm.Bus.X64.Rms.minS_toNat] at c3
    change (!decide ((g 102).toNat < min (g 32).toNat (env.load 17 0 8).toNat)) = true at c3
    rw [eS, toNat_ofNat_lt hst] at c3
    have := of_decide_eq_false c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c3
    omega
  · have c2 := hc.2.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have c3 := hc.2.1
    beta_reduce at c3
    change (!CmpOp.apply .ult .W64 (g 102) ((ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 0 8)).eval env)) = true at c3
    rw [ult64, ProverAsm.Bus.X64.Rms.minS_toNat] at c3
    change (!decide ((g 102).toNat < min (g 32).toNat (env.load 17 0 8).toNat)) = true at c3
    rw [eS, toNat_ofNat_lt hst] at c3
    have := of_decide_eq_false c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c3
    omega
  · -- a gap: the open run up to the run's start
    have c2 := hc.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have hgap : (g 102).toNat < identityPairs[j].1 := by have := of_decide_eq_false c2; omega
    have hok := e440_4
    have ht := t440_k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := q440) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have g32 := keeps_eval (env := env) hk (j := 32) (by decide)
    have lv : ∀ (j : Nat) (T : Sym), (j, T) ∈ ([(54, .var 102), (42, ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 0 8)),
        (37, .var 100), (38, .ptr 17 0)] ++ run0) → gOf (σE w440.S2 k459 17 34) env j = T.eval env :=
      fun _ _ h => lkAll_eval hl h
    have g54 : (gOf (σE w440.S2 k459 17 34) env 54).toNat = (g 102).toNat := by
      rw [lv 54 (.var 102) (by simp)]; rfl
    have g42 : (gOf (σE w440.S2 k459 17 34) env 42).toNat = min (g 32).toNat identityPairs[j].1 := by
      rw [lv 42 (ProverAsm.Bus.X64.Rms.minS (.var 32) (.load 17 0 8)) (by simp), ProverAsm.Bus.X64.Rms.minS_toNat]
      change min (g 32).toNat (env.load 17 0 8).toNat = _
      rw [eS, toNat_ofNat_lt hst]
    have g38 : gOf (σE w440.S2 k459 17 34) env 38 = pairsP m0 + BitVec.ofNat 64 (16 * j) := by
      rw [lv 38 (.ptr 17 0) (by simp)]
      show env.base 17 + BitVec.ofInt 64 0 = _
      rw [ProverAsm.Bus.X64.Rms.base_of (j := 104) (n := 16) rfl, g104, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    have hadv : advN (gOf (σE w440.S2 k459 17 34) env 43) (gOf (σE w440.S2 k459 17 34) env 48)
        (gOf (σE w440.S2 k459 17 34) env 37) = pairsP m0 + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [keeps_eval hk (j := 43) (by decide), keeps_eval hk (j := 48) (by decide), lv 37 (.var 100) (by simp)]
      exact adv_run hP0 hPn hL.fin hj c0 c1 g48
    refine .done _ ⟨_, .inr (.inr ⟨fstep hpre hS hA (fun h => h.1) (A := q440) (B := k459) (locA := 712)
      (locB := 712) rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm
      (fun _ ⟨_, hq, _⟩ => nomatch hq) (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712) k459_kinds rfl
      (fun j b len hj h => absurd (no_new (B := k459) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq)
      ⟨tq', mq', lf_keep hL rfl (keeps_sub hk (by decide)) (h3 hok), by rw [g54]; exact hfst, ?_, ?_,
        ⟨j, T, 0, ?_, ?_,
        qf_keep hT rfl (keeps_sub hk (by decide)),
        rs_zero fun j h1 h2 => by
          rw [lv j (.lit 0) (List.mem_append_right _ (List.mem_map.mpr
            ⟨j - 132, List.mem_range.mpr (by omega), by rw [show 132 + (j - 132) = j by omega]⟩))]
          rfl⟩⟩, g54⟩)⟩
    · rw [g54, g42]; omega
    · rw [g42, g32]; show _ ≤ (g 32).toNat; omega
    · intro _
      refine ⟨⟨hj.le, by decide, fun h => absurd h (by decide), fun _ => ⟨?_, ?_⟩⟩, ?_⟩
      · rw [hadv, Nat.min_eq_left (by omega)]
      · rw [g38, ite_eq_left_of_eq_true _ _ (eq_true hj)]
      · rw [g42]; exact pastJ_gap hs hj (by omega)
    · rw [hmsg, g42, g54, g32, show env.vars 32 = g 32 from rfl, hd, openSum_gap (hd ▸ hP) hpos (by omega),
        Nat.min_comm identityPairs[j].1]
      simp only [add4_eq, zero_add, add_assoc, fR, SplitEq.sum]

end

end ProverAsm.Bus.X64.Fams
