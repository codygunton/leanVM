module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowLoads
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellKit
public import ProverX64V3Clmul.Hints.Dlog.Ends

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `g^k` and its home slot

`pow_start`: from `Pc`'s (`4870`) or `Fp`'s (`4926`) start, `k`'s stride covered, R12 `k / 64`:
`g^k` (`GPow::pow`, the inlined product) in RAX, its home slot in the `Mem`'s index in RDI, the tag
bit's shift in R8, the tags in R9, at the tag test (`4899`, `4956`); or the bounds panic, a stop.
The walk's environment: region `5` the stride `strides[k / 64]`, `6` the lookup `.LCPI484_1`, both
read-only.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr)
open ProverX64V3Clmul.Hints.FindProof (mixB homeOf kOf)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- **At the tag test** (`4899`, `4956`), `t` the table, `K` the exponent: RAX `g^K`, RBX
`K % 64`, RCX the index's mask, RDX its slot count, RDI the home slot of `g^K`, R8 the tag bit's shift, R9 the tags,
R11 the `Mem`. -/
structure TagRegs (c : Ctx) (h : GPowHdr) (t : GPow) (K : Nat) (m : MachineData) : Prop where
  rax : reg m .rax = (t.pow K).lane.toBitVec
  rbx : reg m .rbx = BitVec.ofNat 64 (K % 64)
  rcx : reg m .rcx = BitVec.ofNat 64 ((idxOf h t).n - 1)
  rdx : reg m .rdx = BitVec.ofNat 64 (idxOf h t).n
  rdi : reg m .rdi = BitVec.ofNat 64 (homeOf (idxOf h t) (t.pow K).lane.toBitVec)
  r8 : reg m .r8 = mixB (t.pow K).lane.toBitVec >>> (idxOf h t).e
  r9 : reg m .r9 = h.index.tags
  r11 : reg m .r11 = c.ma

end

public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

omit [Host] in
/-- A word's byte, as a walk's known word gives it. -/
theorem byte_of_word {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [ProverX64V3Clmul.Hints.get?_of_wordAt h hi, ProverX64V3Clmul.Hints.byteOf_eq', hx]

omit [Host] in
/-- The lookup `.LCPI484_1` is the walk's. -/
theorem lcpi_ro [Kraken.Labels] : (addrOf lcpiLabel, 16) ∈ roData := by
  simp [roData, lcpi1Label, lcpiLabel]

/-- **`g^k`'s walk** (`4870` or `4926` from `sPowK iS`; `5053`, `5122` from `sPowB`, the frame's
`al` aligned): its environment's regions, the stride `strides[K / 64]` and the lookup, are well
formed, and the machine matches. -/
theorem pow_env {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data) {K : Nat}
    (hcov : K / 64 < s.mem.g.strides.size) (h11 : reg st.data .r11 = c.ma)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64)) {iS : Sym}
    (hiS : ∀ ex ro ret, iS.eval (c.env st.data ex ro ret) = BitVec.ofNat 64 (K % 64))
    {al : List Nat} (hal : ∀ o ∈ al, o % 16 = 8) (ret : BitVec 64) :
    let env := c.env st.data [(s.hm.gh.strides + BitVec.ofNat 64 (8 * (K / 64)), 8),
      (addrOf lcpiLabel, 16)] [5, 6] ret
    env.WFRo ∧ Match env { sPow iS al with known := (sPow iS al).known ++ c27Words } st.data := by
  intro env
  have hon := h.run.on
  have H := hon.held
  have gp := H.gp
  set j := K / 64 with hj
  have hcap : s.mem.g.strides.size ≤ s.hm.gh.cap.toNat := gp.1.2.2.2
  have hsb : (s.hm.gh.strides, 8 * s.hm.gh.cap.toNat) ∈ s.blocks :=
    gblock (by simp [GPowHdr.blocks])
  have hlive := H.live _ hsb
  have hle : 8 * j + 8 ≤ 8 * s.hm.gh.cap.toNat := by omega
  have hro := H.roOk _ lcpi_ro
  have hfixB : ∀ r ∈ c.fixedRegs, Apart s.hm.gh.strides (8 * s.hm.gh.cap.toNat) r.1 r.2 := by
    intro r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr _ hsb).symm
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hne hro' he he' ↦ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨E3.sub_mapped hlive.2.1 hle, E3.sub_noWrap hlive.2.2 hle (Nat.succ_pos _)⟩
      · exact ⟨hro.1, hro.2.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact E3.sub_apart hlive.2.2 hle (Nat.succ_pos _) (hfixB r hr)
      · exact (H.ro r (List.mem_append_left _ hr) _ lcpi_ro).symm
    · exfalso
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hne hro'
  refine ⟨hwf, ?_⟩
  have hb5 : env.base 5 = s.hm.gh.strides + BitVec.ofNat 64 (8 * j) :=
    Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl)
  have hb6 : env.base 6 = addrOf lcpiLabel :=
    Env.base_eq (show (c.fixedRegs ++ _)[6]? = some _ from rfl)
  have hwc := H.wconsts
  have hsp := ProverX64V3Clmul.Hints.DlogProof.spill_words hwc.1
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hiN : (iS.eval env).toNat < 64 := by
    rw [hiS, BitVec.toNat_ofNat]; omega
  have hm := hon.handler_match (ex := [(s.hm.gh.strides + BitVec.ofNat 64 (8 * j), 8),
      (addrOf lcpiLabel, 16)]) (ro := [5, 6]) (ret := ret) (regs := [(.r11, .ptr 2 0)])
    (ws := spillWords 6 ++ c27Words) (al := [(strideA, 5, 0)]) (labs := [(lcpiLabel, 6)])
    (bd := (iS, 64) :: alignFact 6 16 :: al.map fun o ↦ alignFactAt 0 o 16)
    (fun l hl ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; exact hb6)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | rfl | ⟨o, ho, rfl⟩
      · exact hiN
      · show (BinOp.apply .and .W64 (env.base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
        rw [hz, hb6]
        have h16 : (addrOf lcpiLabel).toNat % 16 = 0 := hwc.2.1
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      · exact align_ok (show env.regions[0]? = some (c.R - 8#64, frameBytes) from rfl) hon.align
          (hal o ho))
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact h11.trans (ptr2_eval _ _ _ _).symm)
    (fun w hw i hi ↦ by
      simp only [spillWords, c27Words, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · simp only at hi ⊢
        rw [hb6, Nat.zero_add]
        exact byte_of_word hsp.1 (E1.toNat_ofNat_lt (lt_of_lt_of_eq (E1.wordAt_lt hsp.1) (by norm_num))) hi
      · simp only at hi ⊢
        rw [hb6, show (8 + i : Nat) = 8 + i from rfl, ← BitVec.ofNat_add_ofNat (n := 64) 8 i,
          ← BitVec.add_assoc]
        exact byte_of_word hsp.2 (E1.toNat_ofNat_lt (lt_of_lt_of_eq (E1.wordAt_lt hsp.2) (by norm_num))) hi
      · exact c27_words h.run.iter E1.env_base0 _ (by simp [c27Words]) i hi
      · exact c27_words h.run.iter E1.env_base0 _ (by simp [c27Words]) i hi)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show BinOp.apply .add .W64 (env.load 2 56 8)
        (BinOp.apply .mul .W64 (env.regs .r12) (BitVec.ofNat 64 8)) = env.base 5 + BitVec.ofInt 64 0
      rw [hz, hb5, hon.l56, show env.regs .r12 = reg st.data .r12 from rfl, h12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm])
  exact hm

/-- **`g^K`** in `pow_env`'s environment: the stride times the first power. -/
theorem powS_at {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data) {K : Nat}
    (hcov : K / 64 < s.mem.g.strides.size) {iS : Sym} {ret : BitVec 64}
    (hiS : iS.eval (c.env st.data [(s.hm.gh.strides + BitVec.ofNat 64 (8 * (K / 64)), 8),
      (addrOf lcpiLabel, 16)] [5, 6] ret) = BitVec.ofNat 64 (K % 64)) :
    (powS iS).eval (c.env st.data [(s.hm.gh.strides + BitVec.ofNat 64 (8 * (K / 64)), 8),
      (addrOf lcpiLabel, 16)] [5, 6] ret) = (s.mem.g.pow K).lane.toBitVec := by
  set env := c.env st.data [(s.hm.gh.strides + BitVec.ofNat 64 (8 * (K / 64)), 8),
    (addrOf lcpiLabel, 16)] [5, 6] ret
  have l5 : env.load 5 0 8 = (s.mem.g.strides[K / 64]!).lane.toBitVec := by
    have hsw := h.run.on.held.gp.2.2.1 (K / 64) hcov
    rw [E1.load_of_wordAt (env := env) (r := 5) (off := 0)
      (by rw [show env.base 5 = _ from Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl),
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsw),
      getElem!_pos s.mem.g.strides (K / 64) hcov, lane_ofNat]
  exact powS_eval l5 hiS (h.run.on.lFirst (Nat.mod_lt _ (by decide)))

/-- **`g^K` and its home slot**: from the walk `hw` (`4870` or `4926`, from `sPowK iS`, `iS` the
walk's `K % 64`), whose leaves are the bounds panic (`8376`) and the tag test (`j`): `TagRegs` at
the tag test, RSI and R12 to R15 kept, the cut kept; or a stop. -/
theorem pow_start {k : Nat} (hpl : Placed ExecuteMem.code k) {cuts : List Nat} {i0 j : Nat}
    {iS : Sym} {cs0 cs1 : List (SBool × Bool)} {S0 S1 : SState}
    (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cuts i0 (sPowK iS) =
      some [⟨cs0, S0, .at 8376⟩, ⟨cs1, S1, .at j⟩])
    (hS0 : S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin S0 [(0, 968, 976)] = true)
    (hS1 : PowLeaf iS S1) {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + i0)) {K : Nat} (hcov : K / 64 < s.mem.g.strides.size)
    (h11 : reg st.data .r11 = c.ma) (h12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64))
    (hiS : ∀ ex ro ret, iS.eval (c.env st.data ex ro ret) = BitVec.ofNat 64 (K % 64))
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + j) →
      ModeRun c s0 L m0 o1 a2 a3 s st'.data → TagRegs c s.hm.gh s.mem.g K st'.data →
      (∀ r ∈ [Reg64.rsi, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hwf, hm⟩ := pow_env h hcov h11 h12 hiS (al := []) (by simp) 0
  set env := c.env st.data [(s.hm.gh.strides + BitVec.ofNat 64 (8 * (K / 64)), 8),
    (addrOf lcpiLabel, 16)] [5, 6] 0 with henv
  have hon := h.run.on
  have hco := hon.held.co
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · exact (h.leaf hwf hm1 hS0.1 hS0.2 (by decide) (by simp) rfl rfl).run.on.panic
      hpl wC8376 boundsCheck_stop hpc1 hstop
  obtain ⟨hrsp, hmem, hrax, hrbx, hrcx, hrdx, hrdi, hr8, hr9, hr11, hkeep⟩ := hS1
  have H1 := h.leaf hwf hm1 hrsp (lim := []) (by simp [writesWithin, hmem]) (by decide) (by simp)
    rfl rfl
  have hy := powS_at h hcov (hiS _ _ _) (ret := 0)
  have hn : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ (idxOf s.hm.gh s.mem.g).e) := by
    rw [hon.l88, ← hco.pow]; rfl
  have he := hco.e_lt
  have hnle := hco.n_le
  have hhl := hco.home_lt (s.mem.g.pow K).lane.toBitVec
  refine cont st1 hpc1 H1 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ fun r hr ↦ hm1.regs r _ (hkeep r hr)
  · exact (hm1.regs _ _ hrax).trans hy
  · exact (hm1.regs _ _ hrbx).trans (hiS _ _ _)
  · rw [show reg st1.data .rcx = _ from hm1.regs _ _ hrcx, maskS_eval hn, ← hco.pow]
  · exact (hm1.regs _ _ hrdx).trans hon.l88
  · rw [show reg st1.data .rdi = _ from hm1.regs _ _ hrdi]
    apply BitVec.eq_of_toNat_eq
    rw [homeS_eval he hn, hy, ← hco.home_eq, E1.toNat_ofNat_lt (by omega)]
  · rw [show reg st1.data .r8 = _ from hm1.regs _ _ hr8, tagShS_eval he hn, hy]
  · exact (hm1.regs _ _ hr9).trans hon.l104
  · exact (hm1.regs _ _ hr11).trans (ptr2_eval _ _ _ _)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
