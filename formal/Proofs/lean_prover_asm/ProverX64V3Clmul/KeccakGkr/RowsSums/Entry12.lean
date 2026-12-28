module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.EntryKit
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Loop12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12

/-!
# `Closure12`: the entry, `__tls_get_addr`'s call, and the worker's slot

- `gE`: the entry's ghosts; `chain_words`, `bounds_ok`: the entry's memory holds the chain's words, the table is aligned and so is the frame;
- `sCall`: from the entry to the call; `atBack`: a machine that goes on from the call's return, with the claim's bytes as they were, is at `c14`;
- `s14`: the worker's slot is found; `s23`: an empty one is made full, with zero sums.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

@[expose] public section

/-- The entry's ghosts: the machine's, then the job's objects, then the worker's block, its number's address and its number. -/
def gE [Kraken.Labels] (x : Cx) (A : OpenAddrs) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG x.m0 fsz j else
    ((cst x A ++ [(36, x.tb), (37, x.tb + addrOf workerIdDtpoffLabel), (38, BitVec.ofNat 64 x.c.worker)]).lookup j).getD 0

/-- The frame's words that the prologue writes: `stop`, then the return address and the pushed registers. -/
def frameW : List Write := ⟨0, 48, 8, .var 3⟩ :: savedWords

/-- **At the call of `__tls_get_addr`**, `g` the entry's ghosts. -/
structure AtCall [Host] (k : Nat) (x : Cx) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 14)
  rsp : rspOf st.data = g 17
  rdi : st.data.regs.get64 .rdi = addrOf (workerId ++ "@TLSLD")
  rbx : st.data.regs.get64 .rbx = x.E.view
  rbp : st.data.regs.get64 .rbp = g 4
  r15 : st.data.regs.get64 .r15 = x.E.env
  words : ∀ w ∈ frameW, ∀ i < 8, ∃ j, w.v = .var j ∧ st.data.dmem.get? (g 17 + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (g j) i)
  same : SameOutside x.m0.dmem st.data.dmem (scratch x.m0 x.S)
  kept : Kept x.m0.dmem st.data.dmem
  df : st.data.df = false

end

public section

section
variable [Kraken.Labels] {x : Cx} {A : OpenAddrs} {I : OpenIn}

theorem gE_fixed (h : Hyp x A I) : Fixed x.m0 x.fsz (gE x A) := by
  have e : ∀ j < 18, gE x A j = fixedG x.m0 fsz j := fun j hj ↦ ite_eq_left hj
  rw [h.hfsz]
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem gE_cst (h : Hyp x A I) : Holds (gE x A) (cst x A) := by
  intro p hp
  have h5 : gE x A 5 = x.E.env := ((gE_fixed h).regs .rdi).trans h.rdi
  simp only [cst, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5
  all_goals rfl

/-- **The chain's words are in memory.** -/
theorem chain_words (h : Hyp x A I) {env : Env} (hc : Holds env.vars (cst x A))
    (hb : ∀ r < 9, env.base r = [env.vars 17, x.E.env, x.E.view, x.E.run + 16#64, x.E.mrc, x.E.fcl, x.E.rowsV, A.cl, addrOf tabL].getD r 0) :
    ∀ w ∈ chainWords, ∀ i < 8, x.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have hs := h.src_inv.1
  have v : ∀ {j : Nat} {b : BitVec 64}, (j, b) ∈ cst x A → env.vars j = b := fun hm ↦ hc _ hm
  have hcl : x.src.cl = A.cl := by rw [h.hsrc]; rfl
  have hB := chain_base h.toGood (env := env) (v (by simp [cst])) (v (by simp [cst])) (v (by simp [cst])) (v (by simp [cst]))
    (by rw [hcl, h.hlc]; exact hb)
  have ws : ∀ {j : Nat} {s : Sym}, j < 6 → s.eval env = [A.claim, A.packV, A.eqV, A.inV, A.gp, A.sumsV].getD j 0 →
      ∀ i < 8, x.m0.dmem.get? (env.base 7 + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (s.eval env) i) := fun hj hv ↦
    StepSums.word_bytes (hs _ hj) (by rw [hb 7 (by decide)]; rfl) (congrArg BitVec.toNat hv)
  have ha : chainWords.all (fun w ↦ decide (w ∈ chainB) || decide (w ∈ [⟨7, 0, 8, .var 53⟩, ⟨7, 8, 8, .var 81⟩, ⟨7, 16, 8, .var 82⟩,
      ⟨7, 24, 8, .var 83⟩, ⟨7, 32, 8, .var 84⟩, ⟨7, 40, 8, .var 85⟩])) = true := by decide +kernel
  intro w hw
  have h1 := List.all_eq_true.mp ha w hw
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · exact hB w h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ws (j := 0) (by decide) (v (by simp [cst]))
  · exact ws (j := 1) (by decide) (v (by simp [cst]))
  · exact ws (j := 2) (by decide) (v (by simp [cst]))
  · exact ws (j := 3) (by decide) (v (by simp [cst]))
  · exact ws (j := 4) (by decide) (v (by simp [cst]))
  · exact ws (j := 5) (by decide) (v (by simp [cst]))

/-- **The alignment facts.** -/
theorem Hyp.bounds (h : Hyp x A I) {env : Env} {g : Nat → BitVec 64} (hf : Fixed x.m0 x.fsz g) (h0 : env.base 0 = g 17) (h8 : env.base 8 = addrOf tabL) :
    ∀ q ∈ bdB, (q.1.eval env).toNat < q.2 :=
  bounds_ok h.toGood hf h0 (by rw [h.hlc]; exact h8) (l := [120, 136, 232, 264, 328, 344]) (by rw [h.hfsz]; decide) (by rw [h.hfsz]; rfl)

/-- The regions of a cut before the slot is found. -/
theorem Hyp.regsB (h : Hyp x A I) {g : Nat → BitVec 64} (hc : Holds g (cst x A)) (h37 : g 37 = x.tb + addrOf workerIdDtpoffLabel) {B : Cut2}
    (hB : regsC fsz B (rosB ++ [(37, 8)]) [] = true) : Regs x B g := by
  refine Regs.of (by rw [h.hfsz]; exact hB) (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) fun p hp ↦ by cases hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h.objB hc p hp
  · rw [List.mem_singleton] at hp
    subst hp
    rw [h37]
    exact ⟨h.num.noWrap, by decide, fun i hi ↦ .inr (in_of h.num.noWrap hi)⟩

end

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **The claim's entry** is at the cut `entry`. -/
theorem atEntry (h : Hyp x A I) : At2 k x.m0 x.fsz x.Out noH entry (fun _ _ ↦ True) (gE x A) ⟨x.m0, Host.addrOf k⟩ := by
  have hf := gE_fixed h
  have hc := gE_cst h
  refine atCut h.toGood hf (h.regsB hc rfl (by decide +kernel)) rfl rfl (Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (h.bounds hf rfl rfl)) trivial
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf x.m0 = gE x A 17 + BitVec.ofInt 64 ((fsz : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact (h.hfsz ▸ hf.base).symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · show x.m0.dmem.get? (gE x A 17 + BitVec.ofNat 64 (fsz + i)) = some (Sym.byteOf (gE x A 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show gE x A 17 + BitVec.ofNat 64 fsz = rspOf x.m0 from h.hfsz ▸ hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := h.stk.2.2 (x.S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · have h8 : w.n = 8 := by
        have : ∀ w ∈ chainWords, w.n = 8 := by decide
        exact this w hw
      refine chain_words h (env := entry.envAt k (gE x A) x.m0) hc (fun r hr ↦ ?_) w hw i (h8 ▸ hi)
      have g5 : gE x A 5 = x.E.env := hc (5, x.E.env) (by simp [cst])
      interval_cases r <;> first | rfl | exact g5
  · have hp' : p ∈ labsB := hp
    simp only [labsB, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> rfl

/-- **To the call.** -/
theorem sCall (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) : Eventually tr (AtCall k x (gE x A)) ⟨x.m0, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hc := gE_cst h
  have hR := h.regsB (B := entry) hc rfl (by decide +kernel)
  have hf := hA.fixed
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hf) wE ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hw : writesWithin wE.S0 dirtyF = true := by decide +kernel
  have hli : limC x.fsz entry dirtyF dirtyF = true := by rw [h.hfsz]; decide
  obtain ⟨-, hS⟩ := leafX h.toGood hA hR hm hw hli
  have rg : ∀ {r : Reg64} {v : Sym}, wE.S0.reg r = some v → st1.data.regs.get64 r = v.eval (entry.envAt k (gE x A) x.m0) := fun hr ↦ hm.regs _ _ hr
  have g5 : gE x A 5 = x.E.env := hc (5, x.E.env) (by simp [cst])
  refine .done _ ⟨hpc.1, hpc.2, (rg (r := .rsp) (v := .ptr 0 0) (by decide +kernel)).trans (BitVec.add_zero _),
    rg (r := .rdi) (v := .label (workerId ++ "@TLSLD")) (by decide +kernel), (rg (r := .rbx) (v := .ptr 2 0) (by decide +kernel)).trans (BitVec.add_zero _),
    rg (r := .rbp) (v := .var 4) (by decide +kernel), (rg (r := .r15) (v := .ptr 1 0) (by decide +kernel)).trans ((BitVec.add_zero _).trans g5),
    fun w hw i hi ↦ ?_, hS.mono fun a ha ↦ ha.elim id fun ⟨q, hq, h0, _⟩ ↦ ?_, hm.kept_ro hA.wf, hm.df.trans h.df⟩
  · have hv : GOk [] [] (entry.envAt k (gE x A) x.m0) (gE x A) := fun _ _ ↦ rfl
    have ok : frameW.all (fun w ↦ wordOk [] [] entry.toCut entry.toCut wE.S0 w && decide (w.r = 0) && decide (w.n = 8) &&
        (match w.v with | .var _ => true | _ => false)) = true := by decide +kernel
    have hw' := List.all_eq_true.mp ok w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw'
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := entry.toCut) (d' := x.m0) (ret' := (Host.addrOf (k + entry.ret)).toBitVec) hv hm w1
    have hb0 : gE x A 17 = b := by rw [← hb, w2]; rfl
    split at w4
    · rename_i j hj
      refine ⟨j, hj, ?_⟩
      rw [hb0]
      have := hby i (by omega)
      rw [hj] at this
      exact this
    · cases w4
  · rw [show dirtyF = [(0, 0, 464)] from rfl, List.mem_singleton] at hq
    subst hq
    exact absurd h0 (by decide)

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
