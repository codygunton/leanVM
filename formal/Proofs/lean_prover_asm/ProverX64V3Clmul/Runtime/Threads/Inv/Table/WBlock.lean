import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WKeep

/-!
# A block's place facts from its symbolic run (the cut, tried on W 66-75)

At a directive `j` of the block W 66-75 (entered at the label 66, from 58, 65 and 105; left at the `xchgb` at 75)
the place fact is **the state the symbolic executor gives after the block's first `j - 66` directives** from the
entry's facts (`BFact`): registers and flags are its terms over the entry's registers and the loads it kept as terms,
of the loop frame (region 0, private: `SmAg`) and the array's pointer and length (region 1, read-only: `RoAg`), the
branches taken on the way its path conditions. Those loads read alike in every later view, so the facts at `j + 1`
follow from those at `j` by the executor alone (`bcore`): nobody writes them. U4's facts at 70-75 (RSI the length,
CF, RAX the array, RDX `[rsp+56]`) are terms of the run (`bf75`); the `jae` at 71 is ruled out by one named fact,
`bFact` (the worker's number below the length, `LoopOk`'s), checked in `bStepOk`.

- `symInb`, `eval_swap`: a term whose loads lie in the regions reads alike under a memory that agrees there;
  `match_swap`: a symbolic state without writes matches under it.
- `bS`, `bC`: the run and its path conditions; `b_ok` (`decide +kernel`): each directive of the block steps to the
  next state, keeps the footprint, and each branch leaves to 60 (the spin, the same facts) or is ruled out by `bFact`.
- `x64ClsB`: `x64ClsT` whose places 68-75 read `BF`. **`ev_blk`**: `Classified.ev` at every directive of the block
  (67-74): 69, 70, 72, 74 (three loads, one of the frame) among them, no longer special.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-! ## Terms under another memory -/

mutual
/-- The term's loads lie in the regions of sizes `sz`. -/
def symInb (sz : List Nat) : Sym → Bool
  | .load r off n => match sz[r]? with | some s => decide (off + n ≤ s) | none => false
  | .loadx .. => false
  | .bin _ _ a b => symInb sz a && symInb sz b
  | .un _ _ a => symInb sz a
  | .tern _ _ a b c => symInb sz a && symInb sz b && symInb sz c
  | .ite c a b => sbInb sz c && symInb sz a && symInb sz b
  | _ => true
/-- The condition's loads lie in the regions of sizes `sz`. -/
def sbInb (sz : List Nat) : SBool → Bool
  | .not b => sbInb sz b
  | .and b c | .or b c | .beq b c => sbInb sz b && sbInb sz c
  | .ite c a b => sbInb sz c && sbInb sz a && sbInb sz b
  | .cmp _ _ a b => symInb sz a && symInb sz b
  | .msb _ a => symInb sz a
  | _ => true
end

/-- The memory `d` agrees with the environment's on its regions. -/
def MemAg (env : Env) (d : DataMem) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
    d.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i)

variable [Kraken.Labels] in
mutual
theorem eval_swap {env : Env} {d : DataMem} (h : MemAg env d) :
    ∀ v, symInb (env.regions.map (·.2)) v = true → v.eval { env with mem0 := d } = v.eval env
  | .load r off n, hv => by
    simp only [symInb, List.getElem?_map] at hv
    cases hr : env.regions[r]? with
    | none => simp [hr] at hv
    | some bn =>
      obtain ⟨b, n'⟩ := bn
      simp only [hr, Option.map_some, decide_eq_true_eq] at hv
      simp only [Sym.eval, Env.load, Env.base, hr, Option.map_some, Option.getD_some]
      congr 2
      exact List.map_congr_left fun i hi ↦ by rw [h r b n' hr (off + i) (by simp at hi; omega)]
  | .loadx .., hv => by simp [symInb] at hv
  | .bin _ _ a b, hv => by
    simp only [symInb, Bool.and_eq_true] at hv
    simp only [Sym.eval, eval_swap h a hv.1, eval_swap h b hv.2]
  | .un _ _ a, hv => by simp only [symInb] at hv; simp only [Sym.eval, eval_swap h a hv]
  | .tern _ _ a b c, hv => by
    simp only [symInb, Bool.and_eq_true] at hv
    simp only [Sym.eval, eval_swap h a hv.1.1, eval_swap h b hv.1.2, eval_swap h c hv.2]
  | .ite c a b, hv => by
    simp only [symInb, Bool.and_eq_true] at hv
    simp only [Sym.eval, sbeval_swap h c hv.1.1, eval_swap h a hv.1.2, eval_swap h b hv.2]
  | .lit _, _ | .reg _, _ | .var _, _ | .ptr _ _, _ | .label _, _ | .retAddr, _ | .vreg _ _, _ => rfl
theorem sbeval_swap {env : Env} {d : DataMem} (h : MemAg env d) :
    ∀ c, sbInb (env.regions.map (·.2)) c = true → c.eval { env with mem0 := d } = c.eval env
  | .not b, hv => by simp only [sbInb] at hv; simp only [SBool.eval, sbeval_swap h b hv]
  | .and b c, hv | .or b c, hv | .beq b c, hv => by
    simp only [sbInb, Bool.and_eq_true] at hv
    simp only [SBool.eval, sbeval_swap h b hv.1, sbeval_swap h c hv.2]
  | .ite c a b, hv => by
    simp only [sbInb, Bool.and_eq_true] at hv
    simp only [SBool.eval, sbeval_swap h c hv.1.1, sbeval_swap h a hv.1.2, sbeval_swap h b hv.2]
  | .cmp _ _ a b, hv => by
    simp only [sbInb, Bool.and_eq_true] at hv
    simp only [SBool.eval, eval_swap h a hv.1, eval_swap h b hv.2]
  | .msb _ a, hv => by simp only [sbInb] at hv; simp only [SBool.eval, eval_swap h a hv]
  | .lit _, _ | .flagCF, _ | .flagZF, _ | .flagSF, _ | .flagOF, _ => rfl
end

/-- A symbolic state without writes, labels, bounds, aliases, known memory or vector registers, whose terms' loads
lie in its regions. -/
def symOk (S : SState) : Bool :=
  S.mem.isEmpty && S.labels.isEmpty && S.bounds.isEmpty && S.aliases.isEmpty && S.known.isEmpty &&
    S.vregs.isEmpty && allRegs.all (fun r ↦ (S.reg r).all (symInb S.regions)) &&
    [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of].all (fun f ↦ f.all (sbInb S.regions))

theorem mem_allRegs (r : Reg64) : r ∈ allRegs := by cases r <;> simp [allRegs]

variable [Kraken.Labels] in
/-- **A symbolic state without writes matches under a memory that agrees on its regions.** -/
theorem match_swap {env : Env} {S : SState} {x : MachineData} {d : DataMem} (hm : Match env S x) (h : MemAg env d)
    (hok : symOk S = true) (hsz : env.regions.map (·.2) = S.regions) :
    Match { env with mem0 := d } S { x with dmem := d } := by
  simp only [symOk, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hw, hl⟩, hb⟩, ha⟩, hk⟩, hv⟩, hr⟩, hf⟩ := hok
  have hrg : ∀ r v, S.reg r = some v → symInb (env.regions.map (·.2)) v = true := fun r v hv' ↦ by
    have := hr r (mem_allRegs r); rw [hv'] at this; rw [hsz]; simpa using this
  have hfl : ∀ f ∈ [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of], ∀ b, f = some b →
      SBool.eval { env with mem0 := d } b = SBool.eval env b := fun f hfm b hb ↦ by
    have := hf f hfm; rw [hb] at this
    exact sbeval_swap h b (by rw [hsz]; simpa using this)
  obtain ⟨h1, h2, h3, h4⟩ := hm.flags
  exact {
    regs := fun r v hv' ↦ (hm.regs r v hv').trans (eval_swap h v (hrg r v hv')).symm
    flags := ⟨fun b hb ↦ (h1 b hb).trans (hfl _ (by simp) b hb).symm,
      fun b hb ↦ (h2 b hb).trans (hfl _ (by simp) b hb).symm,
      fun b hb ↦ (h3 b hb).trans (hfl _ (by simp) b hb).symm,
      fun b hb ↦ (h4 b hb).trans (hfl _ (by simp) b hb).symm⟩
    regions := hm.regions
    mem := fun r b n _ i _ ↦ by simp [memByte, hw, findWrite]
    labels := fun l r h' ↦ by simp [hl] at h'
    bounds := fun x n h' ↦ by simp [hb] at h'
    aliases := fun x r o h' ↦ by simp [ha] at h'
    outside := fun _ _ ↦ rfl
    known := fun w hw' ↦ by simp [hk] at hw'
    roRegions := hm.roRegions
    vregs := fun r ls h' ↦ by simp [SState.vreg, hv, vlookup] at h'
    df := hm.df }

/-! ## The block's run -/

/-- The block's entry: the loop frame (region 0, at RSP) and the array's pointer and length (region 1, R14 + 576),
both read-only. -/
def bS0 : SState := initRo [0, 1] [72, 16] [(.rsp, .ptr 0 0), (.r14, .ptr 1 (-576))]

/-- The block's run: the state and path conditions at place `66 + n`. -/
def bRun : Nat → Option (SState × List (SBool × Bool))
  | 0 => some (bS0, [])
  | n + 1 => (bRun n).bind fun (S, cs) ↦ match wCode[66 + n]? with
    | some (.label _) => some (S, cs)
    | _ => match opAt wCode (66 + n) S with
      | some (S', .fall) => some (S', cs)
      | some (S', .cond c _) => some (S', cs ++ [(c, false)])
      | _ => none

/-- The state at place `j` of the block. -/
def bS (j : Nat) : SState := ((bRun (j - 66)).map (·.1)).getD bS0
/-- The path conditions at place `j`. -/
def bC (j : Nat) : List (SBool × Bool) := ((bRun (j - 66)).map (·.2)).getD []

/-- **The block's named fact**: the worker's number `[rsp+8]` is below the array's length (`LoopOk`). -/
def bFact : SBool := .cmp .ult .W64 (.load 0 8 8) (.load 1 8 8)

/-- The registers the loop's facts read kept from the entry. -/
def keep0 (S : SState) : Bool := LK.idleR.regs.all fun r ↦ S.reg r == bS0.reg r

/-- **Directive `J` of the block**: it steps to the next place's state, no write, the footprint kept; a branch's
taken edge goes to the spin (60, the same facts) or is ruled out by `bFact`. -/
def bStepOk (J : Nat) : Bool :=
  symOk (bS J) && keep0 (bS J) && (bC J).all (fun c ↦ sbInb [72, 16] c.1) && match opAt wCode J (bS J) with
    | some (S', .fall) => S' == bS (J + 1) && bC (J + 1) == bC J && symOk S' && keep0 S'
    | some (S', .cond c l) => S' == bS (J + 1) && bC (J + 1) == bC J ++ [(c, false)] && symOk S' && keep0 S' &&
        sbInb [72, 16] c && (c == .not bFact || labelIdx l == some 60)
    | _ => false

theorem b_ok : ∀ J, 67 ≤ J → J ≤ 74 → bStepOk J = true ∧ (bS J).regions = [72, 16] ∧
    (bS J).roRegions = [0, 1] ∧ instrAt wCode J = true := by decide +kernel

theorem b_tab : bS 67 = bS0 ∧ bC 67 = [] ∧ instrAt wCode 75 = true ∧ lk 60 = .idleR ∧ ux 60 = [] ∧
    ∀ j, 60 ≤ j → j ≤ 75 → lk j = .idleR ∨ j = 64 ∨ j = 65 := by decide +kernel

/-! ## The block's facts -/

/-- The block's environment over `d`: the frame at its RSP, the array's pointer and length. -/
def bE (L : PoolLayout) (d : MachineData) : Env :=
  { Env.ofMachine d [(rspOf d, 72), (L.p + BitVec.ofNat 64 poolWorkers, 16)] with roRegions := [0, 1] }

/-- The array's pointer and length in `d` are `m0`'s. -/
def RoArr (L : PoolLayout) (m0 d : DataMem) : Prop :=
  ∀ x, InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 x → d.get? x = m0.get? x

/-- **The place fact at `j` of the block**, from the entry `s0` (the state's registers and flags at the entry, its
memory now): the entry's facts, the run's state and path conditions at `j`. -/
structure BFact [Host] (L : PoolLayout) (m0 : DataMem) (j : Nat) (l s0 : MachineState) : Prop where
  mem : s0.data.dmem = l.data.dmem
  ok : LoopOk L m0 s0
  cnt : CntFact L .idleR s0
  fr : FrR s0
  ro : RoArr L m0 l.data.dmem
  nw : (rspOf s0.data).toNat + 72 ≤ 2 ^ 64
  e0 : Match (bE L s0.data) bS0 s0.data
  ej : Match (bE L s0.data) (bS j) l.data
  cs : ∀ c ∈ bC j, c.1.eval (bE L s0.data) = c.2

/-- The place fact at `j` of the block. -/
def BF [Host] (L : PoolLayout) (m0 : DataMem) (j : Nat) (l : MachineState) : Prop := ∃ s0, BFact L m0 j l s0

open Classical in
/-- **`x64ClsT` whose places 68-75 read the block's facts** (idle). -/
noncomputable def x64ClsB [Host] (L : PoolLayout) (k : Nat) (m0 : DataMem) (Rx : BitVec 64 → Prop)
    (O : Gen.Cls MachineState) : Gen.Cls MachineState :=
  { x64ClsT L k m0 Rx O with
    ph := fun l ↦ match loopIdx k l.pc with
      | some j => if 68 ≤ j ∧ j ≤ 75 then (if BF L m0 j l then some .idle else none) else loopPhT L m0 j l
      | none => O.ph l }

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}

open Classical in
/-- **How `x64ClsB` reads a place of the loop**: at 68-75 the block's facts, elsewhere `x64ClsT`. -/
theorem ph_atB (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) {l : MachineState}
    (hpc : l.pc = Host.addrOf (k + J)) (hb : (68 ≤ J ∧ J ≤ 75) ∨ J < 68) :
    (x64ClsB L k m0 Rx O).ph l = (if 68 ≤ J ∧ J ≤ 75 then (if BF L m0 J l then some .idle else none)
      else (x64ClsT L k m0 Rx O).ph l) ∧ (x64ClsB L k m0 Rx O).rem l = loopRem (lk J) l ∧
      (x64ClsB L k m0 Rx O).wk l = true ∧
      ∀ tb, (x64ClsB L k m0 Rx O).th tb l → lk J ≠ .start → lk J ≠ .none → LoopTh L tb l := by
  obtain ⟨hT1, hT2, hT3, hT4⟩ := ph_atT (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ hpc
  obtain ⟨j0, hf, hle, hno⟩ := loopIdx_at hp hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [x64ClsB, x64ClsT, x64Cls, hpc, hf, tab_first lk_steady hp hJ hf]
  · simp only [x64ClsB, x64ClsT, x64Cls, hpc, hf]
  · unfold x64ClsB; exact hT4
  have hx : (x64ClsB L k m0 Rx O).ph l = if 68 ≤ j0 ∧ j0 ≤ 75 then (if BF L m0 j0 l then some Ph.idle else none)
      else loopPhT L m0 j0 l := by
    unfold x64ClsB; dsimp only; rw [hpc, hf]
  rcases hb with hb | hb
  · obtain rfl : j0 = J := by
      by_contra hne
      have := hno (J - 1) (by omega) (by omega)
      have hi : instrAt wCode (J - 1) = true := by
        have : J - 1 ≤ 74 := by omega
        rcases Nat.lt_or_ge (J - 1) 67 with h | h
        · omega
        · exact (b_ok (J - 1) h this).2.2.2
      rw [hi] at this; cases this
    simp only [hx, hb, and_self, ↓reduceIte]
  · have h1 : ¬ (68 ≤ J ∧ J ≤ 75) := by omega
    have h2 : ¬ (68 ≤ j0 ∧ j0 ≤ 75) := by omega
    simp only [hx, h1, h2, ↓reduceIte, hT1]
    exact loopPhT_congr (tab_first ux_steady hp hJ hf) (tab_first lk_steady hp hJ hf) l

omit [Host] in
/-- A byte `i < n` past `a` is in the `n` bytes at `a`. -/
theorem inRange_add (a : BitVec 64) {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  have e : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [InRange, e, BitVec.toNat_ofNat]; omega

omit [Host] in
/-- A frame byte is the thread's private byte. -/
theorem frame_pv {tb : BitVec 64} {s : MachineState} (hth : LoopTh L tb s) {i : Nat} (hi : i < 72) :
    x64Pv L tb (rspOf s.data + BitVec.ofNat 64 i) := by
  obtain ⟨i', -, hi', htb, hst, -⟩ := hth
  exact ⟨i', hi', htb, .inr (.inr (.inl (hst _ (inRange_add _ hi (by omega)))))⟩

omit [Host] in
/-- The block's environment is well formed: its regions do not wrap and are mapped; both are read-only. -/
theorem bE_wf (hnw : NoWrap L.p poolBytes) (hm0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16)
    {d : MachineData} (hsw : (rspOf d).toNat + 72 ≤ 2 ^ 64) (hfm : Mapped d.dmem (rspOf d) 72)
    (hro : RoArr L m0 d.dmem) : (bE L d).WFRo ∧ ∀ q, ¬ (bE L d).Wr q := by
  have hr : ∀ r b n, (bE L d).regions[r]? = some (b, n) →
      r = 0 ∧ b = rspOf d ∧ n = 72 ∨ r = 1 ∧ b = L.p + BitVec.ofNat 64 poolWorkers ∧ n = 16 := fun r b n h ↦ by
    match r, h with
    | 0, h => simp [bE, Env.ofMachine] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    | 1, h => simp [bE, Env.ofMachine] at h; exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
    | _ + 2, h => simp [bE, Env.ofMachine] at h
  refine ⟨⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r _ b _ n _ hr' _ h ↦ ?_⟩, fun q ⟨r, b, n, h, hr', _⟩ ↦ ?_⟩
  · rcases hr r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hsw
    · unfold NoWrap poolBytes at hnw; unfold poolWorkers; bv_omega
  · rcases hr r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hfm i hi
    · show (d.dmem.get? _).isSome
      rw [hro _ (inRange_add _ hi (by omega))]; exact hm0 i hi
  all_goals rcases hr r b n h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [bE] at hr'

/-- **The block's named fact holds** at the entry's facts. -/
theorem bFact_true {d : MachineData} {pc : Int64} (hok : LoopOk L m0 ⟨d, pc⟩) (hro : RoArr L m0 d.dmem) :
    bFact.eval (bE L d) = true := by
  obtain ⟨-, -, -, -, -, ⟨n, len, hn, hlen, hlt⟩, -⟩ := hok
  have hb0 : (bE L d).base 0 = rspOf d := rfl
  have hb1 : (bE L d).base 1 = L.p + BitVec.ofNat 64 poolWorkers := rfl
  have hmm : (bE L d).mem0 = d.dmem := rfl
  have h0 : (bE L d).load 0 8 8 = BitVec.ofNat 64 n := DrainWalk.load_word (by rw [hb0, hmm]; exact hn)
  have e : ∀ j, L.p + BitVec.ofNat 64 poolWorkers + 8#64 + BitVec.ofNat 64 j =
      L.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 (8 + j) := fun j ↦ by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hin : ∀ j < 8, RoArr L m0 d.dmem → d.dmem.get? (L.p + BitVec.ofNat 64 poolWorkers + 8#64 + BitVec.ofNat 64 j) =
      m0.get? (L.p + BitVec.ofNat 64 poolWorkers + 8#64 + BitVec.ofNat 64 j) := fun j hj h ↦ by
    rw [e]; exact h _ (inRange_add _ (by omega) (by omega))
  have h1 : (bE L d).load 1 8 8 = BitVec.ofNat 64 len := DrainWalk.load_word (by
    rw [hb1, hmm]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [hin j hj hro]; exact hlen.1 j hj
    · rw [← hlen.2]; exact wordOf_congr fun j hj ↦ hin j hj hro)
  have hl : len < 2 ^ 64 := hlen.2 ▸ (wordOf_lt_pow _ _ 8).trans_eq (by norm_num)
  simp only [bFact, SBool.eval, Sym.eval, h0, h1, CmpOp.apply, Pool.low64, BitVec.ult, BitVec.toNat_ofNat,
    decide_eq_true_eq]
  have hw : Width.W64.bits = 64 := rfl
  simp only [hw]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl]; exact hlt

omit [Host] in
/-- **A loop state's binding carries over** to a state with the same RSP whose memory agrees on the private bytes. -/
theorem loopTh_of {tb : BitVec 64} {s : MachineState} {d : MachineData} {pc : Int64} (hth : LoopTh L tb s)
    (hsp : rspOf d = rspOf s.data) (hag : ∀ q, x64Pv L tb q → d.dmem.get? q = s.data.dmem.get? q) :
    LoopTh L tb ⟨d, pc⟩ := by
  have hfr := frame_agree hth fun q hq ↦ hag q hq
  obtain ⟨i, h0, hi, htb, hst, htl, h8, h56⟩ := hth
  refine ⟨i, h0, hi, htb, by rw [hsp]; exact hst, fun a ha ↦ htl a ?_, ?_, ?_⟩ <;> simp only [hsp] at *
  · exact wordAt_of_agree (fun j hj ↦ (hfr 16 (by omega) j hj).symm) ha
  · exact wordAt_of_agree (fun j hj ↦ hfr 8 (by omega) j hj) h8
  · exact wordAt_of_agree (fun j hj ↦ hfr 56 (by omega) j hj) h56

/-- **A state of the run that keeps the footprint has the entry's registers there.** -/
theorem bkeep {d x : MachineData} {S : SState} (he0 : Match (bE L d) bS0 d) (hk : keep0 S = true)
    (hm : Match (bE L d) S x) : ∀ r ∈ LK.idleR.regs, reg x r = reg d r := fun r hr ↦ by
  simp only [keep0, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨v, hv⟩ : ∃ v, bS0.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
  exact (hm.regs r v ((hk r hr).trans hv)).trans (he0.regs r v hv).symm

variable {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A move on `X64.arch` the executor steps in an environment with no writable byte**, its memory the view: its
end as the executor says, memory as it was, no entry. -/
theorem sym_moves (hp : Placed wCode k) {J : Nat} {S S' : SState} {x : Exit} (hq : opAt wCode J S = some (S', x))
    (hx : ∀ l, x ≠ .call l) {env : Env} (hwf : env.WFRo) (hW : ∀ q, ¬ env.Wr q) (hS' : S'.mem = [])
    {s : MachineState} {m : DataMem} (hm0 : env.mem0 = m) (hm : Match env S { s.data with dmem := m })
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) {tb : BitVec 64} {g g' : G} {l : MachineState}
    {es : List Ent} (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Match env S' l.data ∧ PcOk env x (Host.addrOf (k + J + 1)) l ∧ l.data.dmem = m ∧ ∀ e ∈ es, ∀ y ∈ e.bytes, False := by
  have hst := stepS_of_step1Acc (opStep hp hq hwf hm fun l h ↦ absurd h (hx l))
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have h1 : stepS Host.exe (view s m) fun st _ ws ↦ (Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + J + 1)) st) ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, False := by
    rw [hv]; exact stepS.mono (fun _ _ ws h ↦ ⟨h.1, fun sp hsp a ha ↦
      hW a (h.2 sp hsp a (mem_addrs ha).1 (mem_addrs ha).2)⟩) hst
  obtain ⟨hm', hpc'⟩ := hmv.2 (fun _ y ↦ Match env S' y.1.data ∧ PcOk env x (Host.addrOf (k + J + 1)) y.1)
    (.inr ⟨hnl, by change stepS Host.exe (view s m) _; exact stepS.mono (fun st _ _ h _ _ ↦ h.1) h1⟩)
  have hd : ∀ st : MachineState, Match env S' st.data → st.data.dmem = m := fun st h ↦
    (Sym.Match.dmem_eq_ro h hwf hS').trans hm0
  have hq' := quiet_moves (Trk := fun _ ↦ True) hnl (stepS.mono (fun st _ ws h ↦
    ⟨fun sp hsp a ha _ ↦ h.2 sp hsp a ha, fun a _ ↦ by rw [hd st h.1.1]⟩) h1) hmv
  exact ⟨hm', hpc', hd l hm', fun e he y hy ↦ hq' e he y hy trivial⟩

/-- **One step of the block from the entry's facts `d0`** (the entry's registers, the view `m` as memory): to the
next place with its block fact, or to the spin (60) with its place facts; memory as it was, no entry, R13 kept. -/
theorem bcore (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes)
    (hm0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16) {J : Nat} (hJ1 : 67 ≤ J) (hJ2 : J ≤ 74)
    {tb : BitVec 64} {s : MachineState} {m : DataMem} {d0 : MachineData} (hd0 : d0.dmem = m)
    (hth : LoopTh L tb ⟨d0, s.pc⟩) (hok : LoopOk L m0 ⟨d0, s.pc⟩) (hc : CntFact L .idleR ⟨d0, s.pc⟩)
    (hfr : FrR ⟨d0, s.pc⟩) (hro : RoArr L m0 m) (hsw : (rspOf d0).toNat + 72 ≤ 2 ^ 64)
    (he0 : Match (bE L d0) bS0 d0) (hej : Match (bE L d0) (bS J) { s.data with dmem := m })
    (hcs : ∀ c ∈ bC J, c.1.eval (bE L d0) = c.2) (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc)
    {g g' : G} {l : MachineState} {es : List Ent} (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    (∀ e ∈ es, ∀ y ∈ e.bytes, False) ∧ l.data.dmem = m ∧ reg l.data .r13 = reg d0 .r13 ∧
      ((∃ J', 68 ≤ J' ∧ J' ≤ 75 ∧ l.pc = Host.addrOf (k + J') ∧ BFact L m0 J' l ⟨d0, s.pc⟩) ∨
        l.pc = Host.addrOf (k + 60) ∧ LoopOk L m0 l ∧ CntFact L .idleR l ∧ FrR l) := by
  obtain ⟨hwf, hW⟩ := bE_wf hnw hm0 hsw (hd0 ▸ hok.2.2.2.2.1) (hd0 ▸ hro)
  obtain ⟨hb, -, -, -⟩ := b_ok J hJ1 hJ2
  simp only [bStepOk, Bool.and_eq_true] at hb
  obtain ⟨-, hstep⟩ := hb
  have hk : ∀ {S : SState} {x : MachineData}, keep0 S = true → Match (bE L d0) S x →
      ∀ r ∈ LK.idleR.regs, reg x r = reg d0 r := fun hk hm ↦ bkeep he0 hk hm
  have hblk : ∀ {S' : SState}, S' = bS (J + 1) → Match (bE L d0) S' l.data → l.data.dmem = m →
      (∀ c ∈ bC (J + 1), c.1.eval (bE L d0) = c.2) → BFact L m0 (J + 1) l ⟨d0, s.pc⟩ := fun hS hm hl hc' ↦
    ⟨hd0.trans hl.symm, hok, hc, hfr, hl ▸ hro, hsw, he0, hS ▸ hm, hc'⟩
  have hsm : symOk (bS (J + 1)) = true ∧ keep0 (bS (J + 1)) = true := by
    split at hstep
    · simp only [Bool.and_eq_true, beq_iff_eq] at hstep
      obtain ⟨⟨⟨h, -⟩, h1⟩, h2⟩ := hstep; subst h; exact ⟨h1, h2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hstep
      obtain ⟨⟨⟨⟨⟨h, -⟩, h1⟩, h2⟩, -⟩, -⟩ := hstep; subst h; exact ⟨h1, h2⟩
    · simp at hstep
  have hmem : (bS (J + 1)).mem = [] := by
    have := hsm.1; simp only [symOk, Bool.and_eq_true, List.isEmpty_iff] at this; exact this.1.1.1.1.1.1.1
  split at hstep
  · rename_i S' hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    obtain ⟨⟨⟨hS, hC⟩, -⟩, -⟩ := hstep
    subst hS
    obtain ⟨hm, hpcl, hl, hes⟩ := sym_moves hp hq (fun _ h ↦ by cases h) hwf hW hmem (by simp [bE, hd0]) hej hpc hnl hmv
    exact ⟨hes, hl, hk hsm.2 hm .r13 (by simp [LK.regs]), .inl ⟨J + 1, by omega, by omega, hpcl,
      hblk rfl hm hl (by rw [hC]; exact hcs)⟩⟩
  · rename_i S' c lab hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hstep
    obtain ⟨⟨⟨⟨⟨hS, hC⟩, -⟩, -⟩, -⟩, hwhy⟩ := hstep
    subst hS
    obtain ⟨hm, hpcl, hl, hes⟩ := sym_moves hp hq (fun _ h ↦ by cases h) hwf hW hmem (by simp [bE, hd0]) hej hpc hnl hmv
    refine ⟨hes, hl, hk hsm.2 hm .r13 (by simp [LK.regs]), ?_⟩
    simp only [PcOk] at hpcl
    by_cases hce : c.eval (bE L d0) = true
    · simp only [hce, ↓reduceIte] at hpcl
      rcases hwhy with hn | h60
      · rw [hn] at hce
        have := bFact_true hok (hd0 ▸ hro)
        simp [SBool.eval, this] at hce
      · have hpc60 : l.pc = Host.addrOf (k + 60) := hpcl.trans (Placed.label hp (labelIdx_spec h60))
        have hth' : LoopTh L tb ⟨d0, s.pc⟩ := hth
        obtain ⟨h1, h2, h3, -, -⟩ := facts_keep (K := .idleR) hth' (hk hsm.2 hm) (fun f hf ↦ by simp [LK.fls] at hf)
          (fun q _ ↦ by rw [hl, ← hd0]) hok hc hfr
        exact .inr ⟨hpc60, h1, h2, h3⟩
    · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hpcl
      refine .inl ⟨J + 1, by omega, by omega, hpcl, hblk rfl hm hl ?_⟩
      rw [hC]; intro c' hc'
      rcases List.mem_append.1 hc' with h | h
      · exact hcs c' h
      · simp only [List.mem_singleton] at h; subst h; simpa using hce
  · simp at hstep

/-- **`Classified.ev` at every directive of the block W 66-75** (67-74) on `x64ClsB`, from the block's facts alone.
Named premises: `ev_load63`'s `hnl`; the layout's: the array's pointer and length mapped at `S0` (`hm0`), a loop
frame not wrapping (`hstk`). -/
theorem ev_blk (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes)
    (hm0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16) {J : Nat} (hJ1 : 67 ≤ J) (hJ2 : J ≤ 74)
    {P : Gen.Site} {tb : BitVec 64} {g g' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hstk : ∀ s : MachineState, LoopTh L tb s → (rspOf s.data).toNat + 72 ≤ 2 ^ 64)
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hro : Gen.RoAg x64Rd (x64ClsB L k m0 Rx O) ((x64ClsB L k m0 Rx O).roOf p) m)
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  have hJl : J < wCode.length := Nat.lt_of_le_of_lt hJ2 (by decide +kernel)
  obtain ⟨hph1, hrem1, hwk1, hth1⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJl hpc (by omega)
  obtain ⟨-, -, -, -, -, hlk⟩ := b_tab
  have hlkJ : lk J = .idleR := (hlk J (by omega) (by omega)).resolve_right (by omega)
  have hth : LoopTh L tb s := hth1 tb (hsm.1 (by rw [hph]; simp)) (by rw [hlkJ]; decide) (by rw [hlkJ]; decide)
  have hag : ∀ q, x64Pv L tb q → m.get? q = s.data.dmem.get? q := hsm.2
  -- the entry's facts at the view: `d0` and R13
  obtain ⟨rfl, d0, hd0, hsp, h13, hok, hc, hfr, he0, hej, hcs⟩ : p = .idle ∧ ∃ d0 : MachineData, d0.dmem = m ∧
      rspOf d0 = rspOf s.data ∧ reg d0 .r13 = reg s.data .r13 ∧ LoopOk L m0 ⟨d0, s.pc⟩ ∧
      CntFact L .idleR ⟨d0, s.pc⟩ ∧ FrR ⟨d0, s.pc⟩ ∧ Match (bE L d0) bS0 d0 ∧
      Match (bE L d0) (bS J) { s.data with dmem := m } ∧ ∀ c ∈ bC J, c.1.eval (bE L d0) = c.2 := by
    have hkp := fun {s0 : MachineState} (hth0 : LoopTh L tb s0) (hm' : ∀ q, x64Pv L tb q →
        m.get? q = s0.data.dmem.get? q) (h1 : LoopOk L m0 s0) (h2 : CntFact L .idleR s0) (h3 : FrR s0) ↦
      facts_keep (l := ⟨{ s0.data with dmem := m }, s.pc⟩) (K := .idleR) hth0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        hm' h1 h2 h3
    by_cases hJ : J = 67
    · subst hJ
      have hph2 : loopPhT L m0 67 s = some p := by
        rw [← (ph_atT (m0 := m0) (Rx := Rx) (O := O) hp hJl hpc).1]; simpa using hph1.symm.trans hph
      obtain ⟨-, h1, h2, h3, h4⟩ := facts_of (by rw [hlkJ]; rfl) hph2
      rw [hlkJ] at h2 h3 h4
      obtain ⟨k1, k2, k3, -, -⟩ := hkp hth hag h1 h2 h3
      have e0 : Match (bE L { s.data with dmem := m }) bS0 { s.data with dmem := m } :=
        match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by simp [Sym.eval, Env.base, Env.ofMachine, rspOf], by
          show reg s.data .r14 = L.p + BitVec.ofNat 64 poolWorkers + BitVec.ofInt 64 (-576)
          rw [h1.1, BitVec.add_assoc, show BitVec.ofNat 64 poolWorkers + BitVec.ofInt 64 (-576) = 0#64 by decide,
            BitVec.add_zero], trivial⟩ trivial trivial trivial
      obtain ⟨hs67, hc67, -⟩ := b_tab
      exact ⟨(Option.some.inj h4).symm, { s.data with dmem := m }, rfl, rfl, rfl, k1, k2, k3, e0, hs67 ▸ e0,
        by rw [hc67]; simp⟩
    · simp only [show 68 ≤ J ∧ J ≤ 75 from ⟨by omega, by omega⟩, and_self, ↓reduceIte] at hph1
      rw [hph1] at hph
      split at hph
      · next hbf =>
        obtain rfl := (Option.some.inj hph).symm
        obtain ⟨s0, hb⟩ := hbf
        obtain ⟨hbs, -, -, -⟩ := b_ok J (by omega) hJ2
        simp only [bStepOk, Bool.and_eq_true, List.all_eq_true] at hbs
        obtain ⟨⟨⟨hok0, hk0⟩, hcb⟩, -⟩ := hbs
        have hk := bkeep hb.e0 hk0 hb.ej
        have hsp0 : rspOf s.data = rspOf s0.data := hk .rsp (by simp [LK.regs])
        have hth0 : LoopTh L tb s0 := by
          have := loopTh_of (pc := s0.pc) hth hsp0.symm fun q _ ↦ by rw [hb.mem]
          exact this
        have hMA : MemAg (bE L s0.data) m := fun r b n hr i hi ↦ by
          match r, hr with
          | 0, hr =>
            simp [bE, Env.ofMachine] at hr; obtain ⟨rfl, rfl⟩ := hr
            show m.get? _ = s0.data.dmem.get? _
            rw [hb.mem, ← hsp0]; exact hag _ (frame_pv hth hi)
          | 1, hr =>
            simp [bE, Env.ofMachine] at hr; obtain ⟨rfl, rfl⟩ := hr
            have hx := inRange_add (L.p + BitVec.ofNat 64 poolWorkers) hi (by omega)
            show m.get? _ = s0.data.dmem.get? _
            rw [hb.mem, hb.ro _ hx]
            exact (hro _ (by simp [Gen.Cls.roOf, Ph.free, x64ClsB, x64ClsT, x64Cls, hx])).trans rfl
          | _ + 2, hr => simp [bE, Env.ofMachine] at hr
        obtain ⟨-, hrg, -, -⟩ := b_ok J (by omega) hJ2
        obtain ⟨k1, k2, k3, -, -⟩ := hkp hth0 (fun q hq ↦ by rw [hb.mem]; exact hag q hq) hb.ok hb.cnt hb.fr
        refine ⟨rfl, { s0.data with dmem := m }, rfl, hsp0.symm, (hk .r13 (by simp [LK.regs])).symm, k1, k2, k3,
          match_swap hb.e0 hMA (by decide +kernel) rfl, match_swap hb.ej hMA hok0 (by rw [hrg]; rfl),
          fun c hc' ↦ ?_⟩
        rw [← hb.cs c hc']
        exact sbeval_swap hMA c.1 (hcb c hc')
      · cases hph
  have hth0 : LoopTh L tb ⟨d0, s.pc⟩ := loopTh_of hth hsp fun q hq ↦ by rw [hd0]; exact hag q hq
  have hro' : RoArr L m0 m := fun x hx ↦ hro x (by simp [Gen.Cls.roOf, Ph.free, x64ClsB, x64ClsT, x64Cls, hx])
  obtain ⟨hes, -, h13', hcase⟩ := bcore hp hnw hm0 hJ1 hJ2 hd0 hth0 hok hc hfr hro'
    (hsp ▸ hstk s hth) he0 hej hcs hpc hnl hmv
  -- the place after it: idle, R13 as it was
  obtain ⟨J', hJ'l, hJ'b, hpcl, hphl, hlk'⟩ : ∃ J', J' < wCode.length ∧ ((68 ≤ J' ∧ J' ≤ 75) ∨ J' < 68) ∧
      l.pc = Host.addrOf (k + J') ∧ (x64ClsB L k m0 Rx O).ph l = some .idle ∧ lk J' = .idleR := by
    rcases hcase with ⟨J', h1, h2, h3, hbf⟩ | ⟨h3, h1, h2, h4⟩
    · have hJ'l : J' < wCode.length := Nat.lt_of_le_of_lt h2 (by decide +kernel)
      refine ⟨J', hJ'l, .inl ⟨h1, h2⟩, h3, ?_, (hlk J' (by omega) h2).resolve_right (by omega)⟩
      rw [(ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJ'l h3 (.inl ⟨h1, h2⟩)).1]
      simp only [show 68 ≤ J' ∧ J' ≤ 75 from ⟨h1, h2⟩, and_self, ↓reduceIte, show BF L m0 J' l from ⟨_, hbf⟩]
    · have h60 : (60 : Nat) < wCode.length := by decide +kernel
      obtain ⟨-, -, -, -, hux, -⟩ := b_tab
      obtain ⟨-, -, -, -, -, hl60⟩ := b_tab
      refine ⟨60, h60, .inr (by omega), h3, ?_, (hl60 60 (by omega) (by omega)).resolve_right (by omega)⟩
      rw [(ph_atB (m0 := m0) (Rx := Rx) (O := O) hp h60 h3 (.inr (by omega))).1,
        (ph_atT (m0 := m0) (Rx := Rx) (O := O) hp h60 h3).1]
      simp only [show ¬ (68 ≤ 60 ∧ 60 ≤ 75) by omega, ↓reduceIte, loopPhT, UX, hux, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true]
      have hl60' := (hl60 60 (by omega) (by omega)).resolve_right (by omega)
      rw [hl60', loopPh_of (k := .idleR) ⟨by decide, by decide, by decide⟩ ⟨h1, h2, h4⟩]; rfl
  obtain ⟨-, hrem2, hwk2, -⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJ'l hpcl hJ'b
  refine ev_stay (.inl rfl) hphl ?_ (by rw [hwk2, hwk1]) fun e he x hx ↦ ?_
  · rw [hrem2, hrem1, hlk', hlkJ]; simp only [loopRem, h13', h13]
  · obtain ⟨y, hy, -⟩ := hx; exact (hes e he y hy).elim

end

end ProverAsm.Threads.Inv
