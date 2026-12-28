module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Slot
import ProverAsm.Heavy

/-!
# `Plan::new::{closure#0}` (x86-64): the claim's contract

- `entry_at`, `go_entry` (0): no task, or the first. `clos_go`: the tasks left.
- `clos_fn`: **the closure's contract** (`ClosFn`), from `next`'s.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

public section

section
variable [Kraken.Labels] {c : CC}

/-- The entry's ghosts. -/
abbrev gE (c : CC) : Nat → BitVec 64 := entryG c.m0 frameSize labs

theorem entry_regions (he : c.Entry) : entry.regions (gE c) = baseList c := by
  unfold baseList
  rw [← he.rdi]
  rfl

/-- **The base regions are apart**, but for the read-only ones. -/
theorem base_apart (he : c.Entry) {j j' : Nat} {b b' : BitVec 64} {n n' : Nat} (hb : (baseList c)[j]? = some (b, n))
    (hb' : (baseList c)[j']? = some (b', n')) (hne : j ≠ j') (hro : j ∉ baseRo) : Apart b n b' n' := by
  have h0 : j = 0 := by
    have h : j < 6 := (List.getElem?_eq_some_iff.mp hb).1
    have : ∀ j < 6, j ∉ baseRo → j = 0 := by decide
    exact this j h hro
  subst h0
  cases hb
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (base_clean he 0 c.base (frameSize + 8) rfl).2 (base_clean he j' b' n' hb').2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨i', hi', e⟩ := addr_of_range h3 h4
  exact ((CC.ok he).rd (base_rd he (by omega) hb' hi')).2.2 (e ▸ frame_scr (x := c.x) he.fn hi)

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : c.Entry) : c.x.At k [] entry (fun _ _ ↦ True) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  let E := entry.envAt k (gE c) c.m0
  have bs : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (baseList c)[r]? = some (b, n) → E.base r = b := fun {r b n} h ↦
    Env.base_eq (n := n) (by show (entry.regions (gE c))[r]? = _; rw [entry_regions he]; exact h)
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (entry.regions (gE c))[r]? = some (b, n) → (baseList c)[r]? = some (b, n) := fun h ↦ by rwa [entry_regions he] at h
  have hcl : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (entry.regions (gE c))[r]? = some (b, n) → c.x.Clean b n ∧ 0 < n := fun h ↦ base_clean he _ _ _ (hb h)
  have hz : ∀ i < 24, c.m0.dmem.get? (tblAddr + BitVec.ofNat 64 (8 + i)) = some 0 := fun i hi ↦ by
    have := he.consts.2.1 i (by simpa using hi)
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, List.getElem_replicate] at this
    exact this
  refine ⟨(At2.entry2 ⟨fun r b n hr ↦ (hcl hr).1.1, fun r b n hr ↦ (hcl hr).1.2.1,
      fun r r' b b' n n' hro hne hr hr' ↦ base_apart he (hb hr) (hb hr') hne hro⟩
    (fun w hw i hi ↦ ?_) (fun r b n hr i hi ho ↦ ho.elim ((hcl hr).1.2.2 i hi).2 fun h ↦ h ((hcl hr).1.2.2 i hi).1) trivial).toRel,
    fun r b n hr i hi ↦ ?_⟩
  · change c.m0.dmem.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval E) i)
    have hgot : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → i < 8 →
        c.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf ((Kraken.label! l).toBitVec) i) := fun l h1 h2 h8 ↦ by
      rw [Nat.zero_add]
      exact bytes_of_wordAt (he.fn.got l h1 h2).1 i h8
    simp only [labWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only at hi ⊢
      rw [bs (r := 2) rfl, Nat.zero_add]
      exact bytes_of_wordAt he.consts.1 i hi
    · simp only at hi ⊢
      rw [bs (r := 2) rfl, hz i (by omega)]
      exact congrArg some (by simp [Sym.eval, Sym.byteOf])
    · simp only at hi ⊢
      rw [bs (r := 2) rfl, show 16 + i = 8 + (8 + i) by omega, hz (8 + i) (by omega)]
      exact congrArg some (by simp [Sym.eval, Sym.byteOf])
    · simp only at hi ⊢
      rw [bs (r := 2) rfl, show 24 + i = 8 + (16 + i) by omega, hz (16 + i) (by omega)]
      exact congrArg some (by simp [Sym.eval, Sym.byteOf])
    · simp only at hi ⊢
      rw [bs (r := 3) rfl]
      exact hgot "malloc" (by simp [runtimeSyms]) (by decide) hi
    · simp only at hi ⊢
      rw [bs (r := 4) rfl]
      exact hgot "realloc" (by simp [runtimeSyms]) (by decide) hi
    · simp only at hi ⊢
      rw [bs (r := 5) rfl]
      exact hgot "free" (by simp [runtimeSyms]) (by decide) hi
  · refine ⟨((hcl hr).1.2.2 i hi).1.nil, fun hro ↦ ?_⟩
    exact ((CC.ok he).wr r b n (hb hr) hro i hi).imp_right .inl

/-- **The entry** (0): no task, or the first one. -/
theorem go_entry (he : c.Entry) (hp : Placed code k) {n : Nat}
    (ih : c.start < c.stop → ∀ g' st2, c.x.At k [] task (P_task c c.start []) g' st2 → GO rt tb stop c n [] st2) :
    GO rt tb stop c n [] ⟨c.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) he
  have hf := hA.at2.fixed
  have h1 := stop_lt he
  have h2 := he.start
  have e1 : (entry.envAt k (gE c) c.m0).vars Reg64.rsi.idx = BitVec.ofNat 64 c.start := (hf.regs .rsi).trans he.rsi
  have e2 : (entry.envAt k (gE c) c.m0).vars Reg64.rdx.idx = BitVec.ofNat 64 c.stop := (hf.regs .rdx).trans he.rdx
  have hcd : ((SBool.cmp .ult .W64 (.var Reg64.rsi.idx) (.var Reg64.rdx.idx)).not).eval (entry.envAt k (gE c) c.m0) = decide (¬ c.start < c.stop) := by
    rw [eval_not, ult_eval (E := entry.envAt k (gE c) c.m0) (a := .var Reg64.rsi.idx) (b := .var Reg64.rdx.idx) e1 e2 h2 h1, decide_not]
  refine .runs (hA.walk hp wEnt ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  · have h0 := of_decide_eq_true (hcd.symm.trans hc.1)
    obtain ⟨h3, h4, h5⟩ := hA.exit hm hpc (lim := lim0) ok_exit.1
    have e : prevBlocks (fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) c.start c.stop = [] := by unfold prevBlocks; rw [show c.stop - c.start = 0 by omega]; rfl
    exact go_ret he ⟨h3, h4, h5, hm.df.trans he.fn.df, _, by rw [e], fun _ h ↦ absurd h List.not_mem_nil, .nil, fun t a b ↦ absurd (Nat.lt_of_le_of_lt a b) h0⟩ n
  · have h0 := Classical.not_not.mp (of_decide_eq_false (hcd.symm.trans hc.1))
    have hw := edgeOk2_within ok_entry
    have hbE : BaseG c (gE c) := ⟨hf.base_eq, (hf.regs .rdi).trans he.rdi, rfl, rfl, rfl, rfl⟩
    have hg : ∀ j < 22, gOf σTask0 (entry.envAt k (gE c) c.m0) j = gE c j := fun j hj ↦ gOf_lt (m := 22) (by decide) hj _
    have l1 : (Sym.load 1 0 8).eval (entry.envAt k (gE c) c.m0) = c.e.cap := load_wordAt' (by
      rw [show (entry.envAt k (gE c) c.m0).base 1 = c.e.env from Env.base_eq (n := 8) ((congrArg (fun l : List Region ↦ l[1]?) (entry_regions he)).trans rfl), BitVec.add_zero]
      exact (he.words (c.e.env, c.e.cap.toNat) (by simp [PlanEnv.words])).1)
    have hsm : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦
      frame_same hA (mA := []) rfl hbE hm hw (by decide) hq
    refine ih h0 _ st' (at_task he hA hm hpc ok_entry (hs := fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) ⟨hm.df.trans he.fn.df, hbE.keep hg, l1, e2, e1, Nat.le_refl _, h0,
      by simp [prevBlocks], ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, .nil⟩, fun q hq ↦ hsm q fun h ↦ ?_,
      fun t' a b ↦ absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _)⟩ ?_)
    · obtain ⟨i, hi, rfl⟩ := at_off h
      exact ((CC.ok he).rd hq).2.2 (frame_scr (x := c.x) he.fn hi)
    · show BinOp.apply .add .W64 ((Sym.load 1 0 8).eval (entry.envAt k (gE c) c.m0)) (BitVec.ofNat 64 8) = _
      rw [l1, add64]

/-- **The tasks left**, from a task's start. -/
theorem clos_go (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) (hstp : ∀ st, ProverAsm.Statement.AtAllocFailure st → stop st)
    (hNx : NextFn rt c.S tb stop) : ∀ (n t m : Nat), c.stop - t = n → endsFrom c.ls t n ≤ m → ∀ cur g st, c.x.At k cur task (P_task c t cur) g st →
      GO rt tb stop c m cur st
  | 0, t, _, h, _, _, _, _, hA => by
    obtain ⟨hs, hC, -⟩ := hA.at2.p
    have := hC.hi
    omega
  | n + 1, t, m, h, hm, cur, g, st, hA => by
    rw [endsFrom] at hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    refine .runs ((run_caps he hp hA).monoR fun st1 ⟨g1, h1⟩ ↦ .inr ?_)
    refine .runs ((run_lists he hp h1).monoR fun st2 ⟨g2, h2⟩ ↦ .inr ?_)
    refine .runs ((run_iter he hp h2).monoR fun st3 ⟨g3, h3⟩ ↦ .inr ?_)
    have hEnd : ∀ m, endsFrom c.ls (t + 1) n ≤ m → ∀ cur' g' st2, c.x.At k cur' freed (P_end c t cur') g' st2 → GO rt tb stop c m cur' st2 :=
      fun m hm cur' g' st2 hf ↦ .runs ((run_freed he hp hf).monoR fun st4 ⟨g4, h4⟩ ↦ .inr
        (go_slot he hp h4 fun hlt g5 st5 h5 ↦ clos_go he hbud hp hstp hNx n (t + 1) m (by omega) hm cur' g5 st5 h5))
    refine go_iter he hp hNx h3 fun cur' g' st4 h4 ↦ go_next1 he hbud hp h4 hEnd (fun m r hm g5 st5 h5 ↦ ?_) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine go_hint1 he hbud hp h5 fun cur6 g6 st6 h6 ↦ go_mal he hp hstp h6 fun g7 st7 h7 ↦ ?_
    exact .runs ((run_first he hp h7).monoR fun st8 ⟨g8, h8⟩ ↦ .inr (go_ids he hbud hp hstp hNx hEnd r m (by omega) _ g8 st8 h8))

/-- **The closure's contract in a claim**, with `S` bytes of stack for its callees and `frameSize` for it. -/
theorem clos_fn {S K : Nat} (hbud : rt.budget ≤ S) (hent : Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel = Host.addrOf K)
    (hp : Placed code K) (hstp : ∀ st, ProverAsm.Statement.AtAllocFailure st → stop st) (hNx : NextFn rt S tb stop) :
    ClosFn rt (S + frameSize) tb stop := by
  intro y R W cs m hP
  obtain rfl := hP.block
  rw [hent]
  exact go_entry (c := ⟨y, S, R, W, m⟩) hP hp fun _ g' st2 h ↦
    clos_go (c := ⟨y, S, R, W, m⟩) hP hbud hp hstp hNx _ _ _ rfl (Nat.le_refl _) _ g' st2 h

end

end

#guard_axioms clos_fn

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
