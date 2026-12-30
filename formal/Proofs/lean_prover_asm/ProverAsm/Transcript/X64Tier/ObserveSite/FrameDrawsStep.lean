module

public import ProverAsm.Contract.Prove.FrameDraws
public import ProverAsm.Transcript.X64Tier.Draw
public import ProverAsm.Transcript.X64Tier.ObserveSite.PsSteps
public import ProverAsm.Transcript.X64Tier.ObserveSite.ScalarsStep
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# The challenges drawn in `cpu::prove_execution` from the `ProverState` in its frame

- `drawF_one`: one draw, from a kernel-checked walk to the call of `duplex` (`drawFCheck`): the walk copies the
  challenge before it to the buffer, stores the words `lits` at the first draw and clears the `ground`'s tag, which was
  `0`;
- `drawsF_run`: a run of draws, by induction;
- `copy_last`: the walk that copies the last challenge to the buffer.

**`after_balance_spec`**, **`before_point_spec`**, **`point_draws_spec`**: the nine draws of `prove_execution` after its
claims' start (4867, 5435 and the seven from 5462 to 5573), from `duplex`'s contract and `DrawsPre`.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.FrameDraws
open ProverAsm.Statement.Commit.X64 (frameAt sampledN)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-! ## The checks -/

/-- The callee-saved registers but RSP. -/
@[expose] def savedR : List Reg64 := [.rbp, .rbx, .r12, .r13, .r14, .r15]

/-- **A cut of the fragment** at `i`, the next call returning at `ret`: region 0 the callee's return slot and the frame,
region 1 the buffer; the callee-saved registers their own ghosts; the challenge's slot's words the ghosts 50 to 52; the
`ground`'s tag `0`. -/
@[expose] def cF (s : DrawsSite) (i ret : Nat) : Cut2 where
  i := i
  rs := [(17, s.frame + 8), (15, s.buf)]
  regs := (.rsp, .ptr 0 8) :: savedR.map fun r => (r, .var r.idx)
  words := ⟨0, s.state + 8, 8, .lit 0⟩ :: (List.range 3).map fun t => ⟨0, s.out + 8 + 8 * t, 8, .var (50 + t)⟩
  bounds := [alignFactAt 0 (s.out + 8) 16]
  aliases := [(.var 15, 1, 0)]
  ret := ret

/-- The ghosts of the fragment's cuts. -/
@[expose] def ghostsF (s : DrawsSite) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m else if 50 ≤ j then word m.dmem (frameAt m (s.out + 8 * (j - 50)))
    else regGhost m j

/-- The ranges that the walk before draw `n` writes: the return slot, the `ground`'s tag, the words `lits` before the
first draw, the previous challenge's bytes in the buffer before the others. -/
@[expose] def limF (s : DrawsSite) (n : Nat) : List (Nat × Nat × Nat) :=
  (0, 0, 8) :: (0, s.state + 8, s.state + 16) ::
    if n = 0 then s.lits.map fun q => (0, q.1 + 8, q.1 + 16) else [(1, 24 * (n - 1), 24 * n)]

/-- The walk's memory holds the previous challenge in the buffer. -/
@[expose] def copied (Sy : SState) (n : Nat) : Bool :=
  (List.range 3).all fun k => (List.range 8).all fun t =>
    findWrite 1 (24 * (n - 1) + 8 * k + t) Sy.mem == some (.var (50 + k), t)

/-- **The walk to draw `n`'s call of `duplex`** from `i`, the call returning at `j`. -/
@[expose] def drawFCheck (code : List Directive) (jt : List (Nat × Nat)) (s : DrawsSite) (n i j : Nat) : Bool :=
  match run code jt [j] i (cF s i j).S with
  | some [⟨_, Sy, .call l j'⟩] => l == duplexSym && j' == j &&
      Sy.reg .rdi == some (.ptr 0 ((s.out + 8 : Nat) : Int)) &&
      Sy.reg .rsi == some (.ptr 0 ((s.state + 8 : Nat) : Int)) && Sy.reg .rsp == some (.ptr 0 0) &&
      writesWithin Sy (limF s n) &&
      ((List.range 8).all fun t => findWrite 0 (s.state + 8 + t) Sy.mem == some (.lit 0, t)) &&
      (savedR.all fun r => Sy.reg r == some (.var r.idx)) &&
      if n = 0 then s.lits.all fun q => (List.range 8).all fun t =>
        findWrite 0 (q.1 + 8 + t) Sy.mem == some (.lit q.2, t)
      else copied Sy n
  | _ => false

/-- **The walks of a run of draws** from `i`, draw `n` first, the calls returning at `js`. -/
@[expose] def drawsFCheck (code : List Directive) (jt : List (Nat × Nat)) (s : DrawsSite) : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | n, i, j :: js => drawFCheck code jt s n i j && drawsFCheck code jt s (n + 1) j js

/-- **The walk that copies the last of `n` challenges** to the buffer, from `i` to `j`. -/
@[expose] def copyCheck (code : List Directive) (s : DrawsSite) (n i j : Nat) : Bool :=
  match run code [] [j] i (cF s i j).S with
  | some [⟨_, Sy, .at j'⟩] => j' == j && Sy.reg .rsp == some (.ptr 0 8) &&
      writesWithin Sy [(1, 24 * (n - 1), 24 * n)] && (savedR.all fun r => Sy.reg r == some (.var r.idx)) && copied Sy n
  | _ => false

/-- **The numbers fit**: the state, the challenge's slot and the words `lits` are in the frame and apart, the
challenge's slot is 16-aligned, and the values fit in a word. -/
@[expose] def fits (s : DrawsSite) : Bool :=
  decide (s.state + 240 ≤ s.frame) && decide (s.out + 24 ≤ s.frame) && decide (s.out % 16 = 0) &&
    decide (s.out + 24 ≤ s.state ∨ s.state + 240 ≤ s.out) &&
    s.lits.all fun q => decide (q.1 + 8 ≤ s.frame) && decide (q.1 + 8 ≤ s.state ∨ s.state + 240 ≤ q.1) &&
      decide (q.1 + 8 ≤ s.out ∨ s.out + 24 ≤ q.1) && decide (q.2 < 2 ^ 64)

theorem copied_get {Sy : SState} {n : Nat} (h : copied Sy n = true) :
    ∀ k < 3, ∀ t < 8, findWrite 1 (24 * (n - 1) + 8 * k + t) Sy.mem = some (.var (50 + k), t) := fun k hk t ht => by
  have := List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)) t (List.mem_range.mpr ht)
  simpa only [beq_iff_eq] using this

theorem saved_get {Sy : SState} (h : (savedR.all fun r => Sy.reg r == some (.var r.idx)) = true) :
    ∀ r ∈ savedR, Sy.reg r = some (.var r.idx) := fun r hr => by
  simpa only [beq_iff_eq] using List.all_eq_true.mp h r hr

theorem drawFCheck_run {code : List Directive} {jt : List (Nat × Nat)} {s : DrawsSite} {n i j : Nat}
    (h : drawFCheck code jt s n i j = true) :
    ∃ cs Sy, run code jt [j] i (cF s i j).S = some [⟨cs, Sy, .call duplexSym j⟩] ∧
      Sy.reg .rdi = some (.ptr 0 ((s.out + 8 : Nat) : Int)) ∧ Sy.reg .rsi = some (.ptr 0 ((s.state + 8 : Nat) : Int)) ∧
      Sy.reg .rsp = some (.ptr 0 0) ∧ writesWithin Sy (limF s n) = true ∧
      (∀ t < 8, findWrite 0 (s.state + 8 + t) Sy.mem = some (.lit 0, t)) ∧
      (∀ r ∈ savedR, Sy.reg r = some (.var r.idx)) ∧
      (n = 0 → ∀ q ∈ s.lits, ∀ t < 8, findWrite 0 (q.1 + 8 + t) Sy.mem = some (.lit q.2, t)) ∧
      (n ≠ 0 → copied Sy n = true) := by
  unfold drawFCheck at h
  split at h
  · rename_i cs Sy l j' hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨cs, Sy, hw, h1, h2, h3, h4, fun t ht => ?_, saved_get h6, fun hn q hq t ht => ?_, fun hn => ?_⟩
    · simpa only [beq_iff_eq] using List.all_eq_true.mp h5 t (List.mem_range.mpr ht)
    · rw [ite_eq_left hn] at h7
      simpa only [beq_iff_eq] using
        List.all_eq_true.mp (List.all_eq_true.mp h7 q hq) t (List.mem_range.mpr ht)
    · rwa [ite_eq_right hn] at h7
  · cases h

theorem copyCheck_run {code : List Directive} {s : DrawsSite} {n i j : Nat} (h : copyCheck code s n i j = true) :
    ∃ cs Sy, run code [] [j] i (cF s i j).S = some [⟨cs, Sy, .at j⟩] ∧ Sy.reg .rsp = some (.ptr 0 8) ∧
      writesWithin Sy [(1, 24 * (n - 1), 24 * n)] = true ∧ (∀ r ∈ savedR, Sy.reg r = some (.var r.idx)) ∧
      copied Sy n = true := by
  unfold copyCheck at h
  split at h
  · rename_i cs Sy j' hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨cs, Sy, hw, h1, h2, saved_get h3, h4⟩
  · cases h

theorem fits_get {s : DrawsSite} (h : fits s = true) : s.state + 240 ≤ s.frame ∧ s.out + 24 ≤ s.frame ∧
    s.out % 16 = 0 ∧ (s.out + 24 ≤ s.state ∨ s.state + 240 ≤ s.out) ∧ ∀ q ∈ s.lits, q.1 + 8 ≤ s.frame ∧
      (q.1 + 8 ≤ s.state ∨ s.state + 240 ≤ q.1) ∧ (q.1 + 8 ≤ s.out ∨ s.out + 24 ≤ q.1) ∧ q.2 < 2 ^ 64 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun q hq => ?_⟩
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h5 q hq
  exact ⟨g1, g2, g3, g4⟩

/-! ## The cuts hold -/

section
variable [Host] {s : DrawsSite} {S : Nat} {sponge : Sponge} {m d : MachineData}

/-- The numbers of the regions. -/
theorem drawsPre_nums (h : DrawsPre s S sponge m) : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + s.frame ≤ 2 ^ 64 ∧
    (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S ∧ (reg m .r15).toNat + s.buf ≤ 2 ^ 64 ∧
    ((rspOf m).toNat + s.frame ≤ (reg m .r15).toNat ∨ (reg m .r15).toNat + s.buf ≤ (rspOf m).toNat - S) ∧
    NoWrap Statement.TranscriptTier.rcAddr rcSize ∧
    Apart (rspOf m - BitVec.ofNat 64 S) (S + s.frame) Statement.TranscriptTier.rcAddr rcSize ∧
    Apart Statement.TranscriptTier.rcAddr rcSize (reg m .r15) s.buf := by
  have h1 := h.stack.1
  have hN := Fragment.sub_toNat h1
  have h2 := h.apart
  simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h2
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1, -⟩ := h2
  unfold NoWrap at a1 a3
  have b2' := b2
  unfold Apart at b2'
  rw [hN] at a1 b2'
  exact ⟨h1, by omega, hN, a3, by omega, a2, b1, c1⟩

theorem frameN (h : DrawsPre s S sponge m) {o : Nat} (ho : o < s.frame) :
    (frameAt m o).toNat = (rspOf m).toNat + o := by
  have := (drawsPre_nums h).2.1
  exact toNat_add_ofNat _ _ (by omega)

/-- **The walks' environment at a cut of the fragment.** -/
theorem cF_facts (h : DrawsPre s S sponge m) (hf : fits s = true) (hS : 8 ≤ S) (k i ret : Nat)
    {g : Nat → BitVec 64} (hge : g = ghostsF s m) :
    ((cF s i ret).envAt k g m).WFRo ∧ Match ((cF s i ret).envAt k g m) (cF s i ret).S m ∧
      ((cF s i ret).envAt k g m).regions[0]? = some (Fragment.fragBase m, s.frame + 8) ∧
      ((cF s i ret).envAt k g m).regions[1]? = some (reg m .r15, s.buf) ∧
      ((cF s i ret).envAt k g m).base 0 = Fragment.fragBase m ∧
      ∀ j, (Sym.var j).eval ((cF s i ret).envAt k g m) = ghostsF s m j := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := drawsPre_nums h
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_get hf
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hreg : ((cF s i ret).envAt k g m).regions = [(Fragment.fragBase m, s.frame + 8), (reg m .r15, s.buf)] := by
    rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval ((cF s i ret).envAt k g m) = ghostsF s m j := by rw [hge]; exact fun _ => rfl
  have h0 : ((cF s i ret).envAt k g m).regions[0]? = some (Fragment.fragBase m, s.frame + 8) := by rw [hreg]; rfl
  have hr1 : ((cF s i ret).envAt k g m).regions[1]? = some (reg m .r15, s.buf) := by rw [hreg]; rfl
  have hb0 : ((cF s i ret).envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hb1 : ((cF s i ret).envAt k g m).base 1 = reg m .r15 := Env.base_eq hr1
  have hown : ∀ r : Reg64, ghostsF s m r.idx = reg m r := fun r => by cases r <;> rfl
  have hmap0 : Mapped m.dmem (Fragment.fragBase m) (s.frame + 8) := fun t ht => by
    by_cases h8 : 8 ≤ t
    · rw [Init.frag_at m h8]
      exact h.frame _ (by omega)
    · have h3 : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (Fragment.fragBase m + BitVec.ofNat 64 t) := by
        have h4 : (Fragment.fragBase m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 8 + t := by
          rw [toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]
        exact InRange.mono ((scratch_num n1).mpr (by omega)) (Nat.le_add_right _ _)
      obtain ⟨a, ha, e⟩ := ProverAsm.Commit.X64.InRange.exists h3
      rw [e]
      exact h.stack.2.2 a ha
  refine ⟨ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_, ?_, h0, hr1, hb0, hv⟩
  · rw [hreg] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show (Fragment.fragBase m).toNat + (s.frame + 8) ≤ 2 ^ 64
      omega
    · exact n4
  · rw [hreg] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [hmap0, h.buffer]
  · rw [hreg]
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hx
    show Apart (Fragment.fragBase m) (s.frame + 8) (reg m .r15) s.buf
    unfold Apart
    omega
  · refine Cut2.match_of (fun q hq => ?_) (fun w hw t ht => ?_) (fun q hq => by simp [cF] at hq) (fun q hq => ?_)
      (fun q hq => by simp [cF] at hq) (fun q hq => ?_)
    · rcases List.mem_cons.mp hq with rfl | hq
      · show rspOf m = ((cF s _ ret).envAt k g m).base 0 + BitVec.ofInt 64 8
        rw [hb0]
        exact (BitVec.sub_add_cancel _ _).symm
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
        exact ((hv r.idx).trans (hown r)).symm
    · rcases List.mem_cons.mp hw with rfl | hw
      · refine (congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (s.state + 8 + t))) hb0).trans ?_
        have ht : t < 8 := ht
        dsimp only
        have e := FsAt.tag_zero h.fs h.ground t ht
        rw [Init.frame_add] at e
        rw [Init.frag_at m (by omega), show s.state + 8 + t - 8 = s.state + t by omega, e]
        simp [Sym.eval, Sym.byteOf]
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        have hu := List.mem_range.mp hu
        have ht : t < 8 := ht
        refine (congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (s.out + 8 + 8 * u + t))) hb0).trans ?_
        refine Eq.trans ?_ (congrArg (fun a => some (Sym.byteOf a t)) (hv (50 + u)).symm)
        have hm8 : Mapped m.dmem (frameAt m (s.out + 8 * u)) 8 := fun a ha => by
          rw [Init.frame_add]
          exact h.frame _ (by omega)
        have e := get?_of_word hm8 ht
        rw [Init.frame_add] at e
        rw [Init.frag_at m (by omega), show s.out + 8 + 8 * u + t - 8 = s.out + 8 * u + t by omega, e]
        unfold ghostsF
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simp only [cF, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show (Sym.var 15).eval ((cF s _ ret).envAt k g m) = ((cF s _ ret).envAt k g m).base 1 + BitVec.ofInt 64 0
      rw [hv 15, hb1]
      exact (BitVec.add_zero _).symm
    · simp only [cF, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact align_slot h.align (by omega) hb0 f3

/-- **A byte that the walk before draw `n` writes**, by its address. -/
theorem limF_num (h : DrawsPre s S sponge m) (hS : 8 ≤ S) {n : Nat} {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m, s.frame + 8)) (h1 : env.regions[1]? = some (reg m .r15, s.buf))
    {a : BitVec 64} (ha : InLim env (limF s n) a) :
    ((rspOf m).toNat ≤ a.toNat + 8 ∧ a.toNat < (rspOf m).toNat) ∨
      ((rspOf m).toNat + s.state ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + s.state + 8) ∨
      (n = 0 ∧ ∃ q ∈ s.lits, (rspOf m).toNat + q.1 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + q.1 + 8) ∨
      (n ≠ 0 ∧ (reg m .r15).toNat + 24 * (n - 1) ≤ a.toNat ∧ a.toNat < (reg m .r15).toNat + 24 * n) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := drawsPre_nums h
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
  have hr0 : q.1 = 0 → b = Fragment.fragBase m := fun e => by
    rw [e, h0, Option.some.injEq, Prod.mk.injEq] at hb
    exact hb.1.symm
  simp only [limF, List.mem_cons] at hq
  rcases hq with rfl | rfl | hq
  · obtain rfl := hr0 rfl
    simp only at h3 h4
    exact .inl (by omega)
  · obtain rfl := hr0 rfl
    simp only at h3 h4
    exact .inr (.inl (by omega))
  · by_cases hz : n = 0
    · rw [ite_eq_left hz] at hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      obtain rfl := hr0 rfl
      simp only at h3 h4
      exact .inr (.inr (.inl ⟨hz, u, hu, by omega⟩))
    · rw [ite_eq_right hz] at hq
      obtain rfl := List.mem_singleton.mp hq
      rw [h1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr (.inr (.inr ⟨hz, h3, h4⟩))

/-- **The start's facts after writes to the fragment's bytes**, the sponge `sponge'`. -/
theorem drawsPre_quiet {sponge' : Sponge} (h : DrawsPre s S sponge m) (hf : fits s = true) (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (DrawsWritten s S m)) (hfs : FsAt d.dmem (frameAt m s.state) sponge')
    (hg : sponge'.ground = none) (hdf : d.df = false) (hrsp : rspOf d = rspOf m) (h15 : reg d .r15 = reg m .r15) :
    DrawsPre s S sponge' d := by
  obtain ⟨n1, n2, n3, n4, n5, r1, r2, r3⟩ := drawsPre_nums h
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_get hf
  have hfe : frameAt d s.state = frameAt m s.state := by unfold frameAt; rw [hrsp]
  refine ⟨hdf, by rw [hrsp]; exact h.align, ⟨by rw [hrsp]; exact h.stack.1, by rw [hrsp]; exact h.stack.2.1, fun i hi =>
    by rw [hrsp]; exact hk _ (h.stack.2.2 i hi)⟩, fun i hi => by rw [hrsp]; exact hk _ (h.frame i hi),
    fun i hi => by rw [h15]; exact hk _ (h.buffer i hi), BytesAt.keep h.rc hs fun i hi hc => ?_, by rw [hfe]; exact hfs,
    hg, by rw [hrsp, h15]; exact h.apart⟩
  have hin : InRange Statement.TranscriptTier.rcAddr rcSize (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
    inRange_add _ (by rwa [Init.length_rc] at hi)
  have hbig : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + s.frame) := by unfold NoWrap; rw [n3]; omega
  have hoff : ∀ {o n : Nat} {p : BitVec 64}, o + n ≤ s.frame → 0 < n → InRange (frameAt m o) n p →
      InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) p := fun {o n p} ho hn hp => by
    have hN := frameN h (o := o) (by omega)
    rw [inRange_iff (by rw [hN]; omega), hN] at hp
    rw [inRange_iff hbig, n3]
    omega
  rcases hc with hc | hc | hc | ⟨q, hq, hc⟩ | hc
  · exact apart_not r2 hbig r1 (InRange.mono hc (Nat.le_add_right _ _)) hin
  · exact apart_not r2 hbig r1 (hoff (n := 240) f1 (by decide) hc) hin
  · exact apart_not r2 hbig r1 (hoff (n := 24) f2 (by decide) hc) hin
  · exact apart_not r2 hbig r1 (hoff (n := 8) (f5 q hq).1 (by decide) hc) hin
  · exact apart_not r3 r1 n4 hin hc

end

/-! ## The draws -/

section
variable [Host] {code : List Directive} {k : Nat} {s : DrawsSite} {S : Nat} {sponge : Sponge} {m m0 : MachineData}

omit [Host] in
/-- The bytes that a run from `m0` may write are the ones from a state with the same RSP and R15. -/
theorem written_congr (h1 : rspOf m = rspOf m0) (h2 : reg m .r15 = reg m0 .r15) :
    DrawsWritten s S m = DrawsWritten s S m0 := by
  funext p
  unfold DrawsWritten scratch frameAt
  rw [h1, h2]

/-- The bytes of a challenge copied by a walk. -/
theorem copied_bytes {n i ret : Nat} {g : Nat → BitVec 64} {Sy : SState} {st1 : MachineData}
    (h : DrawsPre s S sponge m) (hf : fits s = true) (hn : 0 < n) (hb : 24 * n ≤ s.buf)
    (hr1 : ((cF s i ret).envAt k g m).regions[1]? = some (reg m .r15, s.buf))
    (hv : ∀ j, (Sym.var j).eval ((cF s i ret).envAt k g m) = ghostsF s m j)
    (hm : Match ((cF s i ret).envAt k g m) Sy st1) (hc : copied Sy n = true) {x : E}
    (hx : BytesAt m.dmem (frameAt m s.out) x.toBytes) :
    BytesAt st1.dmem (reg m .r15 + BitVec.ofNat 64 (24 * (n - 1))) x.toBytes := fun a ha => by
  obtain ⟨f1, f2, -⟩ := fits_get hf
  have ha' : a < 24 := by rwa [NativeProver.Transcript.length_toBytes] at ha
  have hbw := hm.bytesAt_write hr1 (o := 24 * (n - 1) + 8 * (a / 8)) (n := 8) (by omega) (v := .var (50 + a / 8))
    (fun t ht => copied_get hc (a / 8) (by omega) t ht) (a % 8) (by simp; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_map, List.getElem_range,
    show 24 * (n - 1) + 8 * (a / 8) + a % 8 = 24 * (n - 1) + a by omega] at hbw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hbw, hv, ← hx a ha]
  have hm8 : Mapped m.dmem (frameAt m (s.out + 8 * (a / 8))) 8 := fun u hu => by
    rw [Init.frame_add]
    exact h.frame _ (by omega)
  have e := get?_of_word hm8 (i := a % 8) (by omega)
  rw [Init.frame_add, show s.out + 8 * (a / 8) + a % 8 = s.out + a by omega] at e
  rw [Init.frame_add, e]
  unfold ghostsF
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- **One draw.** -/
theorem drawF_one {jt : List (Nat × Nat)} (hp : Placed code k) (hD : DuplexSpec) (hS : duplexStack + 8 ≤ S)
    (hf : fits s = true) {n i j : Nat} (hr : DrawsRun s S sponge n m0 m) (hn : n = 0 ∨ 24 * n ≤ s.buf)
    (hc : drawFCheck code jt s n i j = true) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧ DrawsRun s S sponge (n + 1) m0 st.data)
      ⟨m, Host.addrOf (k + i)⟩ := by
  have h := hr.site
  have h15 : reg m .r15 = reg m0 .r15 := hr.regs .r15 (by simp)
  have hfe : ∀ o, frameAt m o = frameAt m0 o := fun o => by unfold frameAt; rw [hr.rsp]
  obtain ⟨cs, Sy, hw, l2, l3, l4, l1, l5, l6, l7, l8⟩ := drawFCheck_run hc
  obtain ⟨n1, n2, n3, n4, n5, r1, r2, r3⟩ := drawsPre_nums h
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_get hf
  have hDS : duplexStack = 296 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hNo := frameN h (o := s.out) (by omega)
  have hNs := frameN h (o := s.state) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = ghostsF s m := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hr1, hb0, hv⟩ := cF_facts h hf (by omega) k i j hge
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + i)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  have hnum := fun {a : BitVec 64} (ha : InLim ((cF s i j).envAt k g m) (limF s n) a) =>
    limF_num h (by omega) h0 hr1 ha
  have hs0 := hm.sameOutside_within hwf l1
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = frameAt m s.out := (hm.regs _ _ l2).trans (slot_eval hb0 s.out)
  have hrsi : reg st1.data .rsi = frameAt m s.state := (hm.regs _ _ l3).trans (slot_eval hb0 s.state)
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cF s i j).envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hsubN : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m).toNat - 304 := by
    rw [hrsp, hDS, Fragment.sub_toNat (by omega), hfb]
    omega
  have hinF : ∀ {o c : Nat} {p : BitVec 64}, o + c ≤ s.frame → 0 < c → (InRange (frameAt m o) c p ↔
      (rspOf m).toNat + o ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + o + c) := fun {o c p} ho hc => by
    have hN := frameN h (o := o) (by omega)
    rw [inRange_iff (by rw [hN]; omega), hN]
  have hbuf : ∀ {p : BitVec 64}, InRange (reg m .r15) s.buf p ↔
      (reg m .r15).toNat ≤ p.toNat ∧ p.toNat < (reg m .r15).toNat + s.buf := inRange_iff n4
  have hs1 : SameOutside m.dmem st1.data.dmem (DrawsWritten s S m) := hs0.mono fun a ha => by
    rcases hnum ha with h' | h' | ⟨-, q, hq, h'⟩ | ⟨hz, h'⟩
    · exact .inl ((scratch_num n1).mpr (by omega))
    · exact .inr (.inl ((hinF (c := 240) f1 (by decide)).mpr (by omega)))
    · exact .inr (.inr (.inr (.inl ⟨q, hq, (hinF (f5 q hq).1 (by decide)).mpr h'⟩)))
    · exact .inr (.inr (.inr (.inr (hbuf.mpr (by omega)))))
  -- the sponge, its tag written `0`
  have hfs1 : FsAt st1.data.dmem (frameAt m s.state) (sampledN sponge n).2 := by
    refine FsAt.retag h.fs h.ground (fun t ht => ?_) fun t h8 ht => hs0 _ fun hc => ?_
    · have hbw := hm.bytesAt_write h0 (o := s.state + 8) (n := 8) (by omega) (v := .lit 0) l5 t
        (by simp only [List.length_map, List.length_range]; exact ht)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_map, List.getElem_range, Init.frag_at m (by omega),
        show s.state + 8 + t - 8 = s.state + t by omega] at hbw
      rw [Init.frame_add, hbw]
      simp [Sym.eval, Sym.byteOf]
    · rw [Init.frame_add] at hc
      have hN := frameN h (o := s.state + t) (by omega)
      rcases hnum hc with h' | h' | ⟨-, q, hq, h'⟩ | ⟨hz, h'⟩
      · omega
      · omega
      · have := (f5 q hq).2.1
        omega
      · omega
  have hq1 := drawsPre_quiet (d := { st1.data with regs := m.regs }) h hf hk1 hs1 hfs1 h.ground (hm.df.trans h.df)
    rfl rfl
  have hstk : StackOk st1.data duplexStack := by
    refine ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun t ht => hk1 _ ?_⟩
    have h2 : (rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 304 + t := by
      rw [toNat_add_ofNat _ _ (by rw [hsubN]; omega), hsubN]
    have h3 : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8)
        (rspOf st1.data - BitVec.ofNat 64 duplexStack + BitVec.ofNat 64 t) :=
      InRange.mono ((scratch_num n1).mpr (by omega)) (Nat.le_add_right _ _)
    obtain ⟨a, ha, e⟩ := ProverAsm.Commit.X64.InRange.exists h3
    rw [e]
    exact h.stack.2.2 a ha
  have hpre : DuplexPre (sampledN sponge n).2 st1.data := by
    refine ⟨hm.df.trans h.df, hstk, hq1.rc, by rw [hrsi]; exact hfs1, ?_, ?_⟩
    · rw [hrdi]
      intro t ht
      have ht : t < 24 := ht
      rw [Init.frame_add]
      exact hk1 _ (h.frame (s.out + t) (by omega))
    · rw [hrdi, hrsi, disjoint4_iff]
      unfold NoWrap at r1
      unfold Apart at r2
      rw [n3] at r2
      simp only [stackRegion, Apart, NoWrap, hsubN, hNo, hNs, stateSize, scalarSize, hDS] at r2 ⊢
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine call_leaf hpc1 (hD _) hpre fun st2 hpc2 hsp2 ⟨hbytes, hfs2, hso2, hsv2, hdf2⟩ => .done _ ⟨hpc2, ?_⟩
  rw [hrdi] at hbytes hso2
  rw [hrsi] at hfs2 hso2
  have hrsp2 : rspOf st2.data = rspOf m := by
    rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  have hregs2 : ∀ r ∈ savedR, reg st2.data r = reg m r := fun r hr => by
    have hcs : calleeSaved r = true := by
      simp only [savedR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ((hsv2.1 r hcs).trans (hm.regs _ _ (l6 r hr))).trans ((hv r.idx).trans ?_)
    cases r <;> rfl
  have hdN : ∀ {p : BitVec 64}, (InRange (frameAt m s.state) stateSize p ∨ InRange (frameAt m s.out) scalarSize p ∨
      scratch st1.data duplexStack p) →
      ((rspOf m).toNat + s.state ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + s.state + 240) ∨
        ((rspOf m).toNat + s.out ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + s.out + 24) ∨
        ((rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat) := fun {p} hp => by
    rcases hp with hp | hp | hp
    · exact .inl ((hinF (c := 240) f1 (by decide)).mp hp)
    · exact .inr (.inl ((hinF (c := 24) f2 (by decide)).mp hp))
    · unfold scratch at hp
      rw [inRange_iff (by rw [hsubN]; omega), hsubN] at hp
      exact .inr (.inr (by omega))
  have hs2 : SameOutside m.dmem st2.data.dmem (DrawsWritten s S m) := (hs1.trans hso2).mono fun p hp => by
    rcases hp with hp | hp
    · exact hp
    · rcases hdN hp with h' | h' | h'
      · exact .inr (.inl ((hinF (c := 240) f1 (by decide)).mpr h'))
      · exact .inr (.inr (.inl ((hinF (c := 24) f2 (by decide)).mpr h')))
      · exact .inl ((scratch_num n1).mpr h')
  have hsm := sampledN_duplex h.ground
  have hgr : (sampledN sponge (n + 1)).2.ground = none := sampledN_ground (.inr (Nat.succ_pos n))
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2
  refine ⟨drawsPre_quiet h hf hk2 hs2 (by rw [hsm]; exact hfs2) hgr hdf2 hrsp2 (hregs2 .r15 (by simp [savedR])),
    fun a ha => ?_, fun a ha => ?_, fun _ q hq => ?_, hrsp2.trans hr.rsp,
    fun r hr' => (hregs2 r hr').trans (hr.regs r hr'),
    hr.kept.trans hk2, ?_⟩
  · obtain rfl : a = n := by omega
    rw [getD_sampledN_last, sampled_none h.ground, ← hfe]
    exact hbytes
  · -- the challenges before it, in the buffer
    have hz : n ≠ 0 := by omega
    have hle : 24 * n ≤ s.buf := hn.resolve_left hz
    rw [getD_sampledN_succ _ (by omega), ← h15]
    have hb1 : BytesAt st1.data.dmem (reg m .r15 + BitVec.ofNat 64 (24 * a))
        ((sampledN sponge n).1.getD a 0).toBytes := by
      by_cases hl : a + 1 = n
      · have hx := hr.last a hl
        rw [← hfe] at hx
        have := copied_bytes h hf (by omega) hle hr1 hv hm (l8 hz) hx
        rwa [show n - 1 = a by omega] at this
      · have hx := hr.before a (by omega)
        rw [← h15] at hx
        refine BytesAt.keep hx hs0 fun u hu hc => ?_
        have hu : u < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hu
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
        have hN : (reg m .r15 + BitVec.ofNat 64 (24 * a + u)).toNat = (reg m .r15).toNat + (24 * a + u) :=
          toNat_add_ofNat _ _ (by omega)
        rcases hnum hc with h' | h' | ⟨h', -⟩ | ⟨-, h'⟩
        · omega
        · omega
        · exact hz h'
        · omega
    refine BytesAt.keep hb1 hso2 fun u hu hc => ?_
    have hu : u < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hu
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hc
    have hN : (reg m .r15 + BitVec.ofNat 64 (24 * a + u)).toNat = (reg m .r15).toNat + (24 * a + u) :=
      toNat_add_ofNat _ _ (by omega)
    have := hdN hc
    omega
  · -- the words stored at the first draw
    obtain ⟨g1, g2, g3, g4⟩ := f5 q hq
    have hw1 : ∀ t < 8, st1.data.dmem.get? (frameAt m q.1 + BitVec.ofNat 64 t) =
        some (Sym.byteOf (BitVec.ofNat 64 q.2) t) ∨ 0 < n ∧
        st1.data.dmem.get? (frameAt m q.1 + BitVec.ofNat 64 t) = m.dmem.get? (frameAt m q.1 + BitVec.ofNat 64 t) :=
      fun t ht => by
        by_cases hz : n = 0
        · have hbw := hm.bytesAt_write h0 (o := q.1 + 8) (n := 8) (by omega) (v := .lit q.2) (l7 hz q hq) t
            (by simp only [List.length_map, List.length_range]; exact ht)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_map, List.getElem_range, Init.frag_at m (by omega),
            show q.1 + 8 + t - 8 = q.1 + t by omega] at hbw
          exact .inl (by rw [Init.frame_add, hbw]; rfl)
        · refine .inr ⟨by omega, hs0 _ fun hc => ?_⟩
          rw [Init.frame_add] at hc
          have hN := frameN h (o := q.1 + t) (by omega)
          rcases hnum hc with h' | h' | ⟨h', -⟩ | ⟨-, h'⟩
          · omega
          · omega
          · exact hz h'
          · omega
    have hw2 : ∀ t < 8, st2.data.dmem.get? (frameAt m q.1 + BitVec.ofNat 64 t) =
        st1.data.dmem.get? (frameAt m q.1 + BitVec.ofNat 64 t) := fun t ht => hso2 _ fun hc => by
      rw [Init.frame_add] at hc
      have hN := frameN h (o := q.1 + t) (by omega)
      have := hdN hc
      omega
    rw [← hfe]
    by_cases hz : n = 0
    · have e : q.2 = (BitVec.ofNat 64 q.2).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt g4]
      rw [e]
      refine wordAt_of_bytes fun t ht => ?_
      rw [hw2 t ht]
      exact (hw1 t ht).resolve_right fun h' => absurd h'.1 (by omega)
    · have hx := hr.lits (by omega) q hq
      rw [← hfe] at hx
      refine hx.of_agree fun t ht => (hw2 t ht).trans ?_
      refine hs0 _ fun hc => ?_
      rw [Init.frame_add] at hc
      have hN := frameN h (o := q.1 + t) (by omega)
      rcases hnum hc with h' | h' | ⟨h', -⟩ | ⟨-, h'⟩
      · omega
      · omega
      · exact hz h'
      · omega
  · rw [written_congr hr.rsp h15] at hs2
    exact (hr.same.trans hs2).mono fun p hp => hp.elim id id

/-- **A run of draws**, by induction on the calls' returns. -/
theorem drawsF_run {jt : List (Nat × Nat)} (hp : Placed code k) (hD : DuplexSpec) (hS : duplexStack + 8 ≤ S)
    (hf : fits s = true) : ∀ (js : List Nat) (n i : Nat) (m : MachineData), DrawsRun s S sponge n m0 m →
    (n + js.length ≤ 1 ∨ 24 * (n + js.length) ≤ s.buf) → drawsFCheck code jt s n i js = true →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + js.getLastD i) ∧
      DrawsRun s S sponge (n + js.length) m0 st.data) ⟨m, Host.addrOf (k + i)⟩
  | [], _, _, _, hr, _, _ => .done _ ⟨rfl, hr⟩
  | j :: js, n, i, m, hr, hn, hc => by
    simp only [drawsFCheck, Bool.and_eq_true] at hc
    rw [List.length_cons] at hn
    refine Eventually.bind (drawF_one hp hD hS hf hr (by omega) hc.1) fun st ⟨hpc, hr1⟩ => ?_
    obtain ⟨d, pc⟩ := st
    simp only at hpc hr1
    subst hpc
    have := drawsF_run hp hD hS hf js (n + 1) j d hr1 (by omega) hc.2
    rw [List.length_cons, List.getLastD_cons, show n + (js.length + 1) = n + 1 + js.length by omega]
    exact this

/-- Nothing drawn yet. -/
theorem drawsRun_zero (h : DrawsPre s S sponge m) : DrawsRun s S sponge 0 m m :=
  ⟨h, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun h => absurd h (by omega), rfl,
    fun _ _ => rfl, fun _ h => h, fun _ _ => rfl⟩

/-- **The last challenge's copy** to the buffer. -/
theorem copy_last (hp : Placed code k) (hS : 8 ≤ S) (hf : fits s = true) {n i j : Nat} (hz : 0 < n)
    (hn : 24 * n ≤ s.buf) (hr : DrawsRun s S sponge n m0 m) (hc : copyCheck code s n i j = true) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧ DrawsFilled s S sponge n m0 st.data)
      ⟨m, Host.addrOf (k + i)⟩ := by
  have h := hr.site
  have h15 : reg m .r15 = reg m0 .r15 := hr.regs .r15 (by simp)
  have hfe : ∀ o, frameAt m o = frameAt m0 o := fun o => by unfold frameAt; rw [hr.rsp]
  obtain ⟨cs, Sy, hw, l4, l1, l6, l8⟩ := copyCheck_run hc
  obtain ⟨n1, n2, n3, n4, n5, r1, r2, r3⟩ := drawsPre_nums h
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_get hf
  obtain ⟨g, hge⟩ : ∃ g, g = ghostsF s m := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hr1, hb0, hv⟩ := cF_facts h hf hS k i j hge
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ (st := ⟨m, Host.addrOf (k + i)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => .done _ ⟨hpc1, ?_⟩, trivial⟩
  have hs0 : SameOutside m.dmem st1.data.dmem fun a =>
      (reg m .r15).toNat + 24 * (n - 1) ≤ a.toNat ∧ a.toNat < (reg m .r15).toNat + 24 * n :=
    (hm.sameOutside_within hwf l1).mono fun a ⟨q, hq, b, sz, hb, h3, h4⟩ => by
      obtain rfl := List.mem_singleton.mp hq
      rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨h3, h4⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrsp : rspOf st1.data = rspOf m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cF s i j).envAt k g m).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  have hregs : ∀ r ∈ savedR, reg st1.data r = reg m r := fun r hr => by
    refine (hm.regs _ _ (l6 r hr)).trans ((hv r.idx).trans ?_)
    cases r <;> rfl
  have hs1 : SameOutside m.dmem st1.data.dmem (DrawsWritten s S m) := hs0.mono fun a ha =>
    .inr (.inr (.inr (.inr ((inRange_iff n4).mpr (by omega)))))
  have hfr : ∀ o < s.frame, st1.data.dmem.get? (frameAt m o) = m.dmem.get? (frameAt m o) := fun o ho =>
    hs0 _ fun hc => by
    have hN := frameN h ho
    omega
  have hfs1 : FsAt st1.data.dmem (frameAt m s.state) (sampledN sponge n).2 := FsAt.keep h.fs hs0 fun t ht hc => by
    have ht : t < 240 := ht
    rw [Init.frame_add] at hc
    have hN := frameN h (o := s.state + t) (by omega)
    omega
  have hold : ∀ a, a + 1 < n → BytesAt st1.data.dmem (reg m0 .r15 + BitVec.ofNat 64 (24 * a))
      ((sampledN sponge n).1.getD a 0).toBytes := fun a ha => by
    refine BytesAt.keep (hr.before a ha) hs0 fun u hu hc => ?_
    have hu : u < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hu
    rw [← h15, BitVec.add_assoc, ← BitVec.ofNat_add] at hc
    have hN : (reg m .r15 + BitVec.ofNat 64 (24 * a + u)).toNat = (reg m .r15).toNat + (24 * a + u) :=
      toNat_add_ofNat _ _ (by omega)
    omega
  refine ⟨⟨drawsPre_quiet h hf hk1 hs1 hfs1 h.ground (hm.df.trans h.df) hrsp (hregs .r15 (by simp [savedR])),
    fun a ha u hu => ?_, hold, fun hz q hq => ?_, hrsp.trans hr.rsp, fun r hr' => (hregs r hr').trans (hr.regs r hr'),
    hr.kept.trans hk1, ?_⟩, fun a ha => ?_⟩
  · have hu' : u < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hu
    have e := hr.last a ha u hu
    rw [Init.frame_add, ← hfe] at e ⊢
    rw [hfr _ (by omega)]
    exact e
  · obtain ⟨g1, -⟩ := f5 q hq
    refine (hr.lits hz q hq).of_agree fun t ht => ?_
    rw [Init.frame_add, ← hfe]
    exact hfr _ (by omega)
  · rw [written_congr hr.rsp h15] at hs1
    exact (hr.same.trans hs1).mono fun p hp => hp.elim id id
  · by_cases hl : a + 1 = n
    · have hx := hr.last a hl
      rw [← hfe] at hx
      have := copied_bytes h hf hz hn hr1 hv hm l8 hx
      rwa [show n - 1 = a by omega, h15] at this
    · exact hold a (by omega)

end

/-! ## `prove_execution` -/

section
variable [Host] {k S : Nat} {sponge : Sponge} {m : MachineData}

/-- **The challenge after `prove_balance`** (4854 to 4868). -/
theorem after_balance_spec (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hD : DuplexSpec)
    (hS : duplexStack + 8 ≤ S) (hm0 : DrawsPre afterBalance S sponge m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 4868) ∧ DrawsRun afterBalance S sponge 1 m st.data)
      ⟨m, Host.addrOf (k + 4854)⟩ :=
  drawsF_run (jt := [(4858, 4864)]) hp hD hS (by decide) [4868] 0 4854 m (drawsRun_zero hm0) (.inl (by decide))
    (by decide +kernel)

#guard_axioms after_balance_spec

/-- **The challenge before the last point** (5423 to 5436). -/
theorem before_point_spec (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hD : DuplexSpec)
    (hS : duplexStack + 8 ≤ S) (hm0 : DrawsPre beforePoint S sponge m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5436) ∧ DrawsRun beforePoint S sponge 1 m st.data)
      ⟨m, Host.addrOf (k + 5423)⟩ :=
  drawsF_run (jt := [(5426, 5432)]) hp hD hS (by decide) [5436] 0 5423 m (drawsRun_zero hm0) (.inl (by decide))
    (by decide +kernel)

#guard_axioms before_point_spec

/-- **The last point's seven challenges** (5447 to 5579), in the buffer at R15. -/
theorem point_draws_spec (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hD : DuplexSpec)
    (hS : duplexStack + 8 ≤ S) (hm0 : DrawsPre pointDraws S sponge m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5579) ∧ DrawsFilled pointDraws S sponge 7 m st.data)
      ⟨m, Host.addrOf (k + 5447)⟩ := by
  refine Eventually.bind (drawsF_run
    (jt := [(5450, 5459), (5469, 5478), (5488, 5497), (5507, 5516), (5526, 5535), (5545, 5554), (5564, 5570)]) hp hD hS
    (by decide) [5463, 5482, 5501, 5520, 5539, 5558, 5574] 0 5447 m (drawsRun_zero hm0) (.inr (by decide))
    (by decide +kernel)) fun st ⟨hpc, hr⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc hr
  subst hpc
  exact copy_last hp (by omega) (by decide) (by decide) (by decide) hr (by decide +kernel)

#guard_axioms point_draws_spec

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite
