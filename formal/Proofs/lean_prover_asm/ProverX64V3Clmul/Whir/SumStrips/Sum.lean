module

public import ProverX64V3Clmul.Whir.SumStrips.Loop

/-!
# The sparse transform's second pass: from the buffers to a strip's sum

- `toStrips`: the constants, up to the first strip. `repTurn`: one replica more. `toSum`: from a strip's start to the sum of all its replicas.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr xor64 add64 sub64 and64)
open ProverX64V3Clmul.Whir.RunReplica (tw tileAfter noOwn at_of sCut)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 b2 b : BitVec 64 × Nat} {s n : Nat}

theorem sD : Shape L [] [] cD := ⟨rfl, rfl, rfl, rfl⟩

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k kr : Nat} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- **The frame's aligned places.** -/
theorem al16_ok [Kraken.Labels] {env : Env} {f : BitVec 64} (h0 : env.base 0 = f) (h16 : f.toNat % 16 = 8) (hf : f.toNat + 376 ≤ 2 ^ 64) : ∀ q ∈ al16, (q.1.eval env).toNat < q.2 := by
  have e : ∀ o : Nat, o < 376 → o % 16 = 8 → ((alignFactAt 0 o 16).1.eval env).toNat < 1 := fun o ho h8 ↦ by
    have e1 : (alignFactAt 0 o 16).1.eval env = (env.base 0 + BitVec.ofInt 64 (o : Int)) &&& BitVec.ofNat 64 15 := and64 _ _
    rw [e1, h0, BitVec.ofInt_natCast, BitVec.toNat_and, toNat_off (n := 376) (by unfold NoWrap; omega) ho, toNat_ofNat_of (by decide), show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  intro q hq
  have hq : q ∈ [alignFactAt 0 280 16, alignFactAt 0 296 16] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact e 280 (by decide) (by decide)
  · exact e 296 (by decide) (by decide)

/-- The frame's base. -/
theorem base0 {B : Cut2} {d' : MachineData} (hs : Shape L [] [] B) : (B.envAt k g d').base 0 = g 17 := by
  refine Env.base_eq (n := 376) ?_
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hs.rs]; rfl

/-- The frame's place. -/
theorem frameAt (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT A D c m S k bs d B P g st) :
    (g 17).toNat % 16 = 8 ∧ (g 17).toNat + 376 ≤ 2 ^ 64 := by
  have hok := hcl.ok hsg hcl.mapped
  have h1 : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  have h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hok.rsp.2
  have := hcl.h16
  omega

/-- **From the buffers to the first strip.** -/
theorem toStrips (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hA : AT A D c m S k bs d cC (fun g _ ↦ Buf c b1 b2 g) g st) :
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d cD (Hd A D c b1 b2 c.start) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  have hl := step_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  have hlt := hcl.lt
  have hle := hcl.le
  have lowV : ∀ (SS : SState) (env : Env), ∀ j < 80, gOf (σV SS) env j = env.vars j := fun SS env j hj ↦ by
    refine ChunkWalk.gOf_none ?_
    have : ∀ q ∈ σV SS, q.1 ≠ j := fun q hq e ↦ by
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
      have h80 := (by decide : ∀ p ∈ vt1, 80 ≤ p.2) p hp
      simp only at e; omega
    exact List.lookup_eq_none_iff.mpr fun q hq ↦ by simpa using fun e ↦ this q hq e.symm
  have buf : ∀ {g g' : Nat → BitVec 64}, Buf c b1 b2 g → (∀ i < 80, g' i = g i) → Buf c b1 b2 g' := fun h e ↦ h.of fun i hi ↦ e i (by omega)
  -- to `vpackssdw`, and it
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs d (cV 269 vt1) (fun g _ ↦ Buf c b1 b2 g) g st) ?_ fun st2 ⟨g2, h2⟩ ↦ ?_
  · refine walkAt hl hp hok hC sC hA (by simp) noOwn wC (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    have hP := hA.p.p
    obtain ⟨f1, f2⟩ := frameAt hcl hsg hA
    rcases hk with h1 | ⟨rfl, hk⟩
    · have h := conds_mem hcs h1
      have e : noneS.eval (cC.envAt k g st.data) = !decide (c.start < c.stop) := by
        show (!(SBool.cmp .ult .W64 _ _).eval _) = _
        rw [ev_ult]
        show (!decide ((g 4).toNat < (g 3).toNat)) = _
        rw [hP.g3, hP.g4, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
      rw [e] at h; simp at h; omega
    · have h1 := step (P' := fun g _ ↦ Buf c b1 b2 g) (B := cV 268 vt1) hok hC hA sC noOwn sV hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq)
        (al16_ok (f := g 17) ((base0 sV).trans (lowV _ _ 17 (by decide))) f1 f2) fun _ ↦ buf hP (lowV _ _)
      refine .step _ _ (hl _ _ (step268 hp h1.pc)) fun st2 ⟨hpc2, hh⟩ ↦ .done _ ?_
      exact hand (j := 269) hcl hsg (fun g' e ↦ buf h1.p.p e) (weaken h1 fun _ ↦ trivial) hpc2 hh
  -- to `vmovmskps`, and it
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs d (cV 271 vt1) (fun g _ ↦ Buf c b1 b2 g) g st) ?_ fun st3 ⟨g3, h3⟩ ↦ ?_
  · refine walkAt hl hp hok hC sV h2 (by simp) noOwn wV269 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hk⟩ := hk
    obtain ⟨f1, f2⟩ := frameAt hcl hsg h2
    have h1 := step (P' := fun g _ ↦ Buf c b1 b2 g) (B := cV 270 vt1) hok hC h2 sV noOwn sV hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq)
      (al16_ok (f := g2 17) ((base0 sV).trans (lowV _ _ 17 (by decide))) f1 f2) fun _ ↦ buf h2.p.p (lowV _ _)
    refine .step _ _ (hl _ _ (step270 hp h1.pc)) fun st2 ⟨hpc2, hh⟩ ↦ .done _ ?_
    exact hand (j := 271) hcl hsg (fun g' e ↦ buf h1.p.p e) (weaken h1 fun _ ↦ trivial) hpc2 hh
  refine walkAt hl hp hok hC sV h3 (by simp) noOwn wV271 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨rfl, hk⟩ := hk
  obtain ⟨f1, f2⟩ := frameAt hcl hsg h3
  have lo : ∀ i < 50, gOf [(53, Sym.var 4)] ((cV 271 vt1).envAt k g3 st3.data) i = g3 i := fun i hi ↦
    ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 53 by omega)])
  exact .done _ ⟨_, step (B := cD) hok hC h3 sV noOwn sD hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq)
    (al16_ok (f := g3 17) ((base0 sD).trans (lo 17 (by decide))) f1 f2)
    fun _ ↦ ⟨h3.p.p.of lo, h3.p.p.g4, Nat.le_refl _, hlt, fun u _ h1 h2 ↦ absurd h2 (by omega)⟩⟩

omit [Host] in
theorem okP4_loop : LoopOk cP4 σP4 moreP4 4 okP4 := fun lf hk ↦ by
  obtain ⟨i, hs, hk⟩ := at_of hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩ | ⟨h2, h3⟩⟩ := hk
  · exact ⟨i, hs, h1, .inl ⟨h2, h3, h4⟩⟩
  · exact ⟨i, hs, h1, .inr ⟨h2, h3⟩⟩

omit [Host] in
theorem okP1_loop : LoopOk cP1 σP1 moreP1 1 okP1 := fun lf hk ↦ by
  obtain ⟨i, hs, hk⟩ := at_of hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩ | ⟨h2, h3⟩⟩ := hk
  · exact ⟨i, hs, h1, .inl ⟨h2, h3, h4⟩⟩
  · exact ⟨i, hs, h1, .inr ⟨h2, .inr h3⟩⟩

section
variable (hp : Placed code k) (hpr : Placed RunReplica.code kr) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hS : 992 + rt.budget ≤ S) (T : Two A D b1 b2 bs)
include hp hcl hsg T

/-- **From a replica's return to its sum.** -/
theorem addRep (hA : AT A D c m S k bs d cH (Tl A D c b1 b2 s n) g st) : Eventually (Tr rt A D c ids tb m S bs) (RepEnd A D c m S k bs d b1 b2 s (n + 1)) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have eE : El D = D.rows * 16 := rfl
  have hP := hA.p.p
  have hn := nS_at hA
  have own : ∀ {g : Nat → BitVec 64} {e : Nat}, 0 < e → e ≤ 4 → g 57 = b1.1 → g 58 = b2.1 → OwnOk (CX A D c m S bs d) [(57, 24 * e), (58, 24 * e)] g := fun {g e} h0 he h1 h2 ↦ by
    have n1 := T.n1
    have n2 := T.n2
    refine ⟨fun p hp ↦ ?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show Reg _ (g 57) _
        rw [h1, ← BitVec.add_zero b1.1]; exact blkReg (o := 0) T.m1 (hsg.blk b1 T.m1).1 (by omega) (by omega)
      · show Reg _ (g 58) _
        rw [h2, ← BitVec.add_zero b2.1]; exact blkReg (o := 0) T.m2 (hsg.blk b2 T.m2).1 (by omega) (by omega)
    · have ap := T.ap
      show Apart (g 57) _ (g 58) _
      unfold Apart at ap ⊢
      rw [h1, h2]; omega
  have z : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 (8 * 0) := fun x ↦ (BitVec.add_zero x).symm
  have b13 : ∀ {B : Cut2} {e : Nat} {g : Nat → BitVec 64} {d' : MachineData}, Shape L [] [(57, 24 * e), (58, 24 * e)] B → (B.envAt k g d').base 13 = g 57 ∧ (B.envAt k g d').base 14 = g 58 :=
    fun {B e g d'} hs ↦ ⟨Env.base_eq (env := B.envAt k g d') (hs.own_get (i := 0) rfl g), Env.base_eq (env := B.envAt k g d') (hs.own_get (i := 1) rfl g)⟩
  have hmw : BW b1 (mw D s n 0) (48 * D.rows) st.data.dmem := hP.sum.congr fun i _ ↦ by rw [mw, ite_eq_right (by omega)]
  refine walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok hC sCut hA (by simp) noOwn wH (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  have keepB : (∀ q, ¬ scratch m S q → ¬ InLim (cH.envAt k g st.data) [] q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      BW b1 (mw D s n 0) (48 * D.rows) st'.data.dmem ∧ BW b2 (tw (tileAfter D s (n + 1))) (48 * D.rows) st'.data.dmem ∧ Kd A D c s st'.data.dmem := fun hsm ↦ by
    have n1 := T.n1
    have n2 := T.n2
    have hq : ∀ q, ¬ scratchRet m S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h ↦
      hsm q (fun h' ↦ h (LibcWitness.scratch_scratchRet h')) (by rintro ⟨_, h, _⟩; cases h)
    exact ⟨hmw.keep (hsg.blk b1 T.m1).1 (by omega) fun q h ↦ hq q ((hsg.blk b1 T.m1).2 q h).2.2.2,
      hP.tile.keep (hsg.blk b2 T.m2).1 (by omega) fun q h ↦ hq q ((hsg.blk b2 T.m2).2 q h).2.2.2,
      hcl.keepB hsg T.m1 hP.done (Nat.le_of_lt hP.lt) fun q h _ ↦ hq q h⟩
  have lo : ∀ (x y z : Sym) (w : Sym), ∀ i < 57, gOf [(59, x), (60, y), (57, z), (58, w)] (cH.envAt k g st.data) i = g i := fun x y z w i hi ↦
    ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 57 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 58 by omega),
      beq_eq_false_iff_ne.mpr (show i ≠ 59 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 60 by omega)])
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hm4 : maskS.eval (cH.envAt k g st.data) = BitVec.ofNat 64 (4 * (4 * D.rows - 1 + 1)) := by
      show BinOp.apply .and .W64 (BitVec.ofNat 64 576460752303423484) (nS.eval _) = _
      rw [hn, and64, show 4 * (4 * D.rows - 1 + 1) = D.rows * 16 by omega]
      exact mask_all r50
    refine addLoop (e := 4) (o := 0) hp hcl hsg T (by decide) sCut wP4 okP4_loop rfl rfl
      (fun env j hj ↦ ChunkWalk.gOf_none (by simp [σP4, List.lookup, beq_eq_false_iff_ne.mpr (show j ≠ 57 by omega), beq_eq_false_iff_ne.mpr (show j ≠ 58 by omega),
        beq_eq_false_iff_ne.mpr (show j ≠ 59 by omega), beq_eq_false_iff_ne.mpr (show j ≠ 60 by omega)]))
      (fun env j hj ↦ ?_) (fun env ↦ ?_) (fun env ↦ ?_) (4 * D.rows - 1) 0 _ st'
      (step (B := cP4) hok hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) (own (e := 4) (by decide) (by decide) hP.g40 hP.g41) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
        fun hsm ↦ let ⟨a1, a2, a3⟩ := keepB hsm
          ⟨hP.toHd.of (fun i hi ↦ lo _ _ _ _ i (by omega)) a3, hP.g56, hP.next, hP.g40.trans (z _), hP.g41.trans (z _), rfl, hm4, by omega, a1, a2⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> exact add64 _ _
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 4)) (env.vars 60) + _ = _
      rw [add64]; bv_omega
    · show (!(SBool.cmp .eq .W64 _ _).eval env) = _
      rw [ev_eq]; rfl
    · obtain ⟨e13, e14⟩ := b13 (B := cP4) (e := 4) (g := gOf [(59, .lit 0), (60, maskS), (57, .var 40), (58, .var 41)] (cH.envAt k g st.data)) (d' := st'.data) sCut
      have hq : q ∈ [(Sym.bin .add .W64 (.var 40) (.var 59), 13, (0 : Int)), (.bin .add .W64 (.var 41) (.var 59), 14, 0)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact (add64 _ _).trans (congrArg (· + BitVec.ofInt 64 0) e13.symm)
      · exact (add64 _ _).trans (congrArg (· + BitVec.ofInt 64 0) e14.symm)
  · have hm1 : nS.eval (cH.envAt k g st.data) = BitVec.ofNat 64 (1 * (16 * D.rows - 1 + 1)) := by rw [hn]; congr 1; omega
    refine addLoop (e := 1) (o := 16) hp hcl hsg T (by decide) sCut wP1 okP1_loop rfl rfl
      (fun env j hj ↦ ChunkWalk.gOf_none (by simp [σP1, List.lookup, beq_eq_false_iff_ne.mpr (show j ≠ 57 by omega), beq_eq_false_iff_ne.mpr (show j ≠ 58 by omega),
        beq_eq_false_iff_ne.mpr (show j ≠ 59 by omega), beq_eq_false_iff_ne.mpr (show j ≠ 60 by omega)]))
      (fun env j hj ↦ ?_) (fun env ↦ ?_) (fun env ↦ ?_) (16 * D.rows - 1) 0 _ st'
      (step (B := cP1) hok hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) (own (e := 1) (by decide) (by decide) hP.g40 hP.g41) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
        fun hsm ↦ let ⟨a1, a2, a3⟩ := keepB hsm
          ⟨hP.toHd.of (fun i hi ↦ lo _ _ _ _ i (by omega)) a3, hP.g56, hP.next, hP.g40.trans (z _), hP.g41.trans (z _), rfl, hm1, by omega, a1, a2⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> exact add64 _ _
    · show BinOp.apply .sub .W64 (env.vars 60) (BitVec.ofNat 64 1) + _ = _
      rw [sub64]; exact BitVec.sub_add_cancel _ _
    · show (!(SBool.cmp .eq .W64 _ _).eval env) = _
      rw [ev_eq]; rfl
    · obtain ⟨e13, e14⟩ := b13 (B := cP1) (e := 1) (g := gOf [(59, .lit 16), (60, nS), (57, .var 40), (58, .var 41)] (cH.envAt k g st.data)) (d' := st'.data) sCut
      have hq : q ∈ [(Sym.bin .add .W64 (.var 40) (.var 59), 13, (16 : Int)), (.bin .add .W64 (.var 41) (.var 59), 14, 16)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact (add64 _ _).trans (congrArg (· + BitVec.ofInt 64 16) e13.symm)
      · exact (add64 _ _).trans (congrArg (· + BitVec.ofInt 64 16) e14.symm)

include hpr hS in
/-- **The other replicas.** -/
theorem restReps : ∀ t n g st, n + 1 + t + 1 = 2 ^ D.R → AT A D c m S k bs d cG (Nx A D c b1 b2 s n) g st →
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d cS (Sm A D c b1 b2 s (2 ^ D.R - 1)) g st) st := by
  intro t
  have hle := hcl.le
  have one : ∀ n g st, AT A D c m S k bs d cG (Nx A D c b1 b2 s n) g st → Eventually (Tr rt A D c ids tb m S bs) (RepEnd A D c m S k bs d b1 b2 s (n + 1)) st := fun n g st hA ↦ by
    have hP := hA.p.p
    refine Eventually.bindR (repCall (B := cH) (b := b2) (n := n + 1) (s := s) hp hpr hcl hsg hS T.m2 T.n2 hA sG sCut rfl wG rfl rfl hP.g41 hP.g56 hP.next hP.g53
      (by have := hP.lt; omega)) fun st1 h1 ↦ ?_
    refine addRep hp hcl hsg T (weaken (P' := Tl A D c b1 b2 s n) h1 fun h ↦ ?_)
    have n1 := T.n1
    have ap := T.ap
    have N1 := (hsg.blk b1 T.m1).1
    have N2 := (hsg.blk b2 T.m2).1
    rw [h.g]
    refine ⟨⟨⟨hP.toHd.of (fun _ _ ↦ rfl) (hcl.keepB hsg T.m2 hP.done (Nat.le_of_lt hP.lt) fun q a1 a2 ↦ h.same q a2 a1), hP.sum.keep N1 (by rw [n1]; show _ ≤ 24 * (D.rows * 16); omega)
      fun q hq ↦ h.same q (fun h2 ↦ ?_) ((hsg.blk b1 T.m1).2 q hq).2.2.2⟩, hP.g56, hP.next⟩, h.tile⟩
    rw [inRange_iff N1] at hq
    rw [inRange_iff N2] at h2
    unfold Apart at ap; omega
  induction t with
  | zero =>
    intro n g st hn hA
    refine Eventually.monoR (one n g st hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, h1⟩ | ⟨e, h1⟩
    · have := h1.p.p.next; omega
    · rwa [show 2 ^ D.R - 1 = n + 1 by omega]
  | succ t ih =>
    intro n g st hn hA
    refine Eventually.bindR (one n g st hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, h1⟩ | ⟨e, h1⟩
    · exact ih (n + 1) g1 st1 (by omega) h1
    · omega

include hpr hS in
/-- **From a strip's start to its sum.** -/
theorem toSum (hA : AT A D c m S k bs d cD (Hd A D c b1 b2 s) g st) :
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d cS (Sm A D c b1 b2 s (2 ^ D.R - 1)) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have hR := hcl.reps
  have hR0 := Nat.two_pow_pos D.R
  have hle := hcl.le
  have eE : El D = D.rows * 16 := rfl
  have hP := hA.p.p
  refine Eventually.bindR (repCall (B := cF) (b := b1) (n := 0) (s := s) hp hpr hcl hsg hS T.m1 T.n1 hA sD sCut rfl wD rfl rfl hP.g40 rfl hR0 hP.g53
      (by have := hP.lt; omega)) fun st1 h1 ↦ ?_
  have h1 := weaken (P' := Sm A D c b1 b2 s 0) h1 fun h ↦ by
    rw [h.g]
    exact ⟨hP.of (fun _ _ ↦ rfl) (hcl.keepB hsg T.m1 hP.done (Nat.le_of_lt hP.lt) fun q a1 a2 ↦ h.same q a2 a1), h.tile⟩
  have hQ := h1.p.p
  have hn := nS_at h1
  have g37 : g 37 = BitVec.ofNat 64 (2 ^ D.R) := h1.p.con 37 (by decide) (show 37 < 40 by decide)
  have hone : oneRep.eval (cF.envAt k g st1.data) = decide (2 ^ D.R < 2) := by
    rw [oneRep, ev_ult]
    show decide ((g 37).toNat < (BitVec.ofNat 64 2).toNat) = _
    rw [g37, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide)]
  refine walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok hC sCut h1 (by simp) noOwn wF (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  have kept : (∀ q, ¬ scratch m S q → ¬ InLim (cF.envAt k g st1.data) [] q → st'.data.dmem.get? q = st1.data.dmem.get? q) →
      BW b1 (sw D s 0) (48 * D.rows) st'.data.dmem ∧ Kd A D c s st'.data.dmem := fun hsm ↦ by
    have n1 := T.n1
    have hq : ∀ q, ¬ scratchRet m S q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q h ↦
      hsm q (fun h' ↦ h (LibcWitness.scratch_scratchRet h')) (by rintro ⟨_, h, _⟩; cases h)
    exact ⟨hQ.sum.keep (hsg.blk b1 T.m1).1 (by omega) fun q h ↦ hq q ((hsg.blk b1 T.m1).2 q h).2.2.2, hcl.keepB hsg T.m1 hQ.done (Nat.le_of_lt hQ.lt) fun q h _ ↦ hq q h⟩
  rcases hk with ⟨⟨h2, rfl⟩, hk⟩ | ⟨h2, h3 | ⟨rfl, hk⟩⟩
  · have h2 := of_decide_eq_true (hone.symm.trans (conds_mem hcs h2))
    rw [show 2 ^ D.R - 1 = 0 by omega]
    exact .done _ ⟨_, step (B := cS) hok hC h1 sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hsm ↦ ⟨hQ.toHd.of (fun _ _ ↦ rfl) (kept hsm).2, (kept hsm).1⟩⟩
  · have h := conds_mem hcs h3
    rw [noElem, ev_eq] at h
    have h := ofNat_inj (b := 0) (by omega) (by decide) (hn.symm.trans (of_decide_eq_true h))
    omega
  · have h2 := of_decide_eq_false (hone.symm.trans (conds_mem hcs h2))
    refine restReps hp hpr hcl hsg hS T (2 ^ D.R - 2) 0 _ st' (by omega)
      (step (B := cG) hok hC h1 sCut noOwn sG hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hsm ↦ ⟨⟨hQ.toHd.of (fun i hi ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 56 by omega)])) (kept hsm).2, (kept hsm).1⟩, rfl, by omega⟩)

end

end

end

end ProverX64V3Clmul.Whir.SumStrips
