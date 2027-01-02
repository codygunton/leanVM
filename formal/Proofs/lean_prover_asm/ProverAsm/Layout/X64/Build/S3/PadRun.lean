module

public import ProverAsm.Layout.X64.Build.S3.WinsRun
public import ProverAsm.Layout.X64.Build.S3.Wins
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.S3.Cuts
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S3.PadCuts
public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverAsm.Layout.X64.Build.T.Tables
public import ProverAsm.Layout.X64.Build.S3.Rows
public import ProverAsm.Layout.X64.Build.S3.PadWalks
public import ProverAsm.Layout.X64.Build.T.Tables

/-!
# S3's end (x86-64): from 1790 to D3's start (1856)

- `RowsAt`: the rows' numbers. `PadAt`: the padding block's lanes. `PD`: the facts at D3's start.
- `keccak_len`: the execution's `KECCAK` rows' count.
- `PV.keep`: the facts across a walk that writes the frame and `IN_TASK`.
- `lanes_step`: `block_lanes_into`. `end_step`, `padr_step`: the walks. `s3_run`: **S3 from D2's end to D3's start**,
  or a stop.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **The rows' numbers**: `2 ^ L` rounded rows, `L` the model's log; the states' length is theirs. -/
structure RowsAt (a : BuildArgs) (L : Nat) (g : Nat → BitVec 64) : Prop where
  log : nStepsLog a.blocks.size = L
  nine : 9 ≤ L
  small : L ≤ 57
  le : a.blocks.size ≤ 2 ^ L
  steps : stepsOf a = 2 ^ L
  n : g 29 = BitVec.ofNat 64 a.blocks.size
  exec : g 205 = g 29
  rows : g 212 = BitVec.ofNat 64 (2 ^ L)
  blks : g 213 = BitVec.ofNat 64 (2 ^ L / 512)
  lg : g 214 = BitVec.ofNat 64 L
  size : a.blocks.size = a.trace.keccak.size

/-- A task of D3 past the inputs. -/
def Past3 (a : BuildArgs) (L : Nat) : Prop := (a.blocks.size + 511) / 512 < 2 ^ L / 512

/-- **The padding block's lanes**: the `Vec` of `block_lanes_into`, its capacity ghost 206, its buffer 207: live, no
worker's line, of bytes that the runtime could give, apart from the build's blocks. -/
structure PadAt [Host] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (σ : RtState) (ba : BufAddrs) (b : Bufs)
    (d : MachineData) : Prop where
  live : (g 207, 8 * (g 206).toNat) ∈ σ.live
  cap : blockLanesWords 12 ≤ (g 206).toNat ∧ (g 206).toNat < 2 ^ 63
  len : g 208 = BitVec.ofNat 64 (blockLanesWords 12)
  line : ∀ i < T, (g 207, 8 * (g 206).toNat) ≠ lineBlock (sc.lines i)
  loose : ∀ q, InRange (g 207) (8 * (g 206).toNat) q → LooseF σ0 T sc [] m0 q
  apart : ∀ x ∈ blocksE g ba b, BlockApart x (g 207, 8 * (g 206).toNat)
  words : ∀ i < blockLanesWords 12, WordAt d.dmem (g 207 + BitVec.ofNat 64 (8 * i)) 8
    ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto 12 #[] none ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col i).toNat

/-- **The facts at D3's start**: `build`'s windows, the rows' numbers, the padding `Vec`: none (its capacity's word
`-1`), or `PadAt` with its pointer for D3 (ghost 209) and in R13 (ghost 211). -/
def PD [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L, RowsAt a L g ∧ (g 206 = BitVec.allOnes 64 ∧ ¬ Past3 a L ∧ PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX g d ∨
    (g 209 = g 207 ∧ g 211 = g 207) ∧ Past3 a L ∧ PV cold rt S σ0 T pool wp cell sc a cd tb m0 (PadAt σ0 T sc m0 g) g d)

end

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g g' : Nat → BitVec 64} {st st1 : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData →
      Prop} {L : Nat}
  {X X' : RtState → BufAddrs → Bufs → MachineData → Prop}

omit [Host] in
/-- The windows in memories that agree on them. -/
theorem winsAt_of_eq {d d' : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (h : WinsAt d wa ba wins)
    (he : ∀ q, InRange wa (16 * nCols) q → d'.get? q = d.get? q) : WinsAt d' wa ba wins := by
  refine ⟨h.1, fun c hc ↦ ?_⟩
  have hcn : c < nCols := by rw [← h.1]; exact hc
  have hu : ∀ {o v : Nat}, o + 8 ≤ 16 → UsizeAt d (off wa (16 * c + o)) v → UsizeAt d' (off wa (16 * c + o)) v :=
    fun {o v} ho hv ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦
        he _ (by rw [off, add_ofNat_add]; exact inR _ (by omega))
  obtain ⟨w1, w2⟩ := h.2 c hc
  exact ⟨hu (by decide) w1, fun hl ↦ hu (o := 0) (by decide) (w2 hl)⟩

/-- **The facts across a walk** that writes the frame and `IN_TASK`: the bytes that the runtime could give at the
start stay. -/
theorem PV.keep (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE)
    (hp : PV cold rt S σ0 T pool wp cell sc a cd tb m0 X g st.data) {lS : SState} (hm : Match (A.envAt cd g st.data) lS
    st1.data)
    (hw : writesWithin lS limF = true) (he : ∀ j < 200, g' j = g j) (h204 : g' 204 = g 204)
    (hX : ∀ σ ba b, (∀ q, LooseF σ0 T sc [] m0 q → st1.data.dmem.get? q = st.data.dmem.get? q) → X σ ba b st.data →
    X' σ ba b st1.data) :
    PV cold rt S σ0 T pool wp cell sc a cd tb m0 X' g' st1.data := by
  obtain ⟨hB, b, wins, h1, h2, h3, h4, σ, ba, hP, hb, hx⟩ := hp
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hW : ∀ q, InLim (A.envAt cd g st.data) limF q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun q hq ↦
    inLimF h hA (by rw [hrs]; rfl) (by rw [hrs]; rfl) h56 hq
  have hl : ∀ q, LooseF σ0 T sc [] m0 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun hx ↦ by
    have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) hq
    exact (hW q hx).elim hlo.1 hlo.2.1
  have hs : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun x hx q hq ↦
    hl q (looseF_own (hb.byte hx hq).2.1)
  refine ⟨hB.keep (fun j hj ↦ he j (by omega)) hm.df fun q hq ↦ hs _ (by simp [blocksE]) q hq, b, wins, by
      rw [he 94 (by omega)]; exact h1, h2, h3,
    by rw [h204, he 95 (by omega)]; exact h4, σ, ba, hP.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hso fun q
         hq ↦
      (hW q hq).imp_right .inl, hb.keep (fun j hj ↦ he j (by omega)) (fun x hx h0 ↦ ⟨(hb.fresh x hx h0).1, fun i hi ↦
          hk _ ((hb.fresh x hx h0).2.2.1 i hi)⟩)
      (fun x hx _ ↦ hs x hx) (winsAt_of_eq hb.wins fun q hq ↦ hs (g 173, 16 * nCols) (by simp [blocksE]) q hq),
          hX σ ba b hl hx⟩

/-- **`q` across a walk** that writes the frame and `IN_TASK`: its bytes stay. -/
theorem PV.kp (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE)
    (hp : PV cold rt S σ0 T pool wp cell sc a cd tb m0 X g st.data) {lS : SState} (hm : Match (A.envAt cd g st.data) lS
    st1.data)
    (hw : writesWithin lS limF = true) (he : ∀ j < 200, g' j = g j) : Kp g st.data.dmem g' st1.data.dmem := by
  obtain ⟨hB, b, wins, h1, h2, h3, h4, σ, ba, hP, hb, hx⟩ := hp
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
  have hso := hm.sameOutside_within hA.wf hw
  have hW : ∀ q, InLim (A.envAt cd g st.data) limF q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun q hq ↦
    inLimF h hA (by rw [hrs]; rfl) (by rw [hrs]; rfl) h56 hq
  have hl : ∀ q, LooseF σ0 T sc [] m0 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hso q fun hx ↦ by
    have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) hq
    exact (hW q hx).elim hlo.1 hlo.2.1
  exact hb.kp (split_size h1) he fun x hx _ q hq ↦ hl q (looseF_own (hb.byte hx hq).2.1)

/-- **The `Blocks`' length** (ghost 29). -/
theorem blocks_len (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {d : MachineData}
    (hB : PB cd it m0 g d) :
    g 29 = BitVec.ofNat 64 a.blocks.size ∧ a.blocks.size ≤ 2 ^ 57 := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  obtain ⟨-, -, ⟨-, c3, hs, -⟩, -⟩ := h.args
  refine ⟨?_, hs⟩
  rw [hσ 29 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 29 = .load 2 16 8 from rfl]
  exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c3)

omit [Host] in
theorem small1 {n : Nat} (h : n ≤ 2 ^ 57) : (n + 511) / 512 < 2 ^ 64 := by omega

omit [Host] in
theorem small2 {n : Nat} (h : n ≤ 2 ^ 57) : n / 512 < 2 ^ 64 := by omega

omit [Host] in
theorem exp58 {t : Nat} (h : 2 ^ t ≤ 2 ^ 58) : t ≤ 58 := (Nat.pow_le_pow_iff_right (Nat.lt_succ_self 1)).1 h

omit [Host] in
/-- `50 ·` is injective on the numbers of rows, as words. -/
theorem fifty_inj {x y : Nat} (h1 : x ≤ 2 ^ 58) (h2 : y ≤ 2 ^ 57) (h : BitVec.ofNat 64 (50 * x) = BitVec.ofNat 64
    (50 * y)) : x = y := by
  have hx : 50 * x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 50 h1) (by decide)
  have hy : 50 * y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 50 h2) (by decide)
  have h3 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h3
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 49) h3

omit [Host] in
/-- The comparison of the tasks. -/
theorem past_cmp {n r : Nat} {x y : BitVec 64} {v : Bool} (hx : x = BitVec.ofNat 64 ((n + 511) / 512))
    (hy : y = BitVec.ofNat 64 (r / 512)) (hn : n ≤ 2 ^ 57)
    (hr : r ≤ 2 ^ 57) (h : (!CmpOp.apply .ult .W64 x y) = v) : v = false ↔ (n + 511) / 512 < r / 512 := by
  rw [hx, hy, ProverAsm.Commit.X64.Keep.ult_nat (small1 hn) (small2 hr)] at h
  rw [← h]
  simp

omit [Host] in
/-- The execution is one of the regions of the build's cuts. -/
theorem kept_exec [Host] {it : BitVec 64} : (proveBuildLoc.exec m0, 296) ∈ keptRegions it m0 := by
  unfold keptRegions buildRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- **The execution's `KECCAK` rows' count** (`240` into it) is the trace's, as at the start. -/
theorem keccak_len (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {d : MachineData}
    {l : Nat → BitVec 64 × Nat} {σ : RtState} (h18 : g 18 = proveBuildLoc.exec m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l [] (fun _ ↦ False) σ d) :
    (Sym.load 1 240 8).eval (c1790.envAt cd g d) = BitVec.ofNat 64 a.trace.keccak.size := by
  have hu : UsizeAt m0.dmem (off (off (off (proveBuildLoc.exec m0) 56) 160) 24) a.trace.keccak.size :=
    h.args.1.2.2.2.2.2.1.2.2.2.2.2.1.2.1
  have e : off (off (off (proveBuildLoc.exec m0) 56) 160) 24 = proveBuildLoc.exec m0 + BitVec.ofNat 64 240 := by
    rw [off, off, off, add_ofNat_add, add_ofNat_add]
  rw [e] at hu
  have hw : WordAt d.dmem (g 18 + BitVec.ofNat 64 240) 8 a.trace.keccak.size := by
    rw [h18]
    refine (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).of_agree fun i hi ↦ ?_
    rw [add_ofNat_add]
    have hin : InRange (proveBuildLoc.exec m0) 296 (proveBuildLoc.exec m0 + BitVec.ofNat 64 (240 + i)) :=
        inR _ (by omega)
    have hrb : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 := by
      unfold buildReads
      exact List.mem_cons_self
    have hr : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
      List.mem_append_left _ hrb
    have hk : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0)
        (proveBuildLoc.exec m0 + BitVec.ofNat 64 (240 + i)) := ⟨_, kept_exec, hin⟩
    have hoff := (region_off h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))) hin).1
    rw [entry_scratch h] at hoff
    refine P.same _ ?_
    rintro (hx | hx | hx | ⟨b, hb, -⟩ | hx)
    · refine keep_dispatch h hS8 hk (fun hs ↦ hoff ?_) hx
      have h1 := h.rtPre.1.1
      have hs : InRange (rspOf m0 - BitVec.ofNat 64 S) S (proveBuildLoc.exec m0 + BitVec.ofNat 64 (240 + i)) := hs
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs
      omega
    · have := h.frame.inFrag_iff.1 hx
      have h1 := h.rtPre.1.1
      omega
    · have hpw := List.pairwise_append.1 (List.pairwise_append.1 (List.pairwise_append.1 h.front_pw).1).1
      exact Fragment.not_apart (h.read hr).1.1 (h.read (List.mem_append_right _ (List.mem_singleton_self _))).1.1 hin hx
        (hpw.2.2 _ hrb _ (List.mem_singleton_self _))
    · exact absurd hb List.not_mem_nil
    · exact hx
  exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' hw

/-- The rows' numbers' ghosts from a leaf's. -/
theorem rowsAt_of (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {d : MachineData}
    (hB : BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d)
    {E : Env} (hv : E.vars = g) (h58 : stepsOf a ≤ 2 ^ 58) {lf : Leaf} (hc : AllOf (fun p : SBool × Bool ↦
    p.1.eval E = p.2) lf.conds)
    (c1 : lf.conds.contains (eqR, false) = true) (c2 : lf.conds.contains (eqE, false) = true) (he : g' 29 = g 29)
    (h205 : g' 205 = (Sym.load 1 240 8).eval E)
    (h240 : (Sym.load 1 240 8).eval E = BitVec.ofNat 64 a.trace.keccak.size) (hk64 : a.trace.keccak.size < 2 ^ 64)
    (h212 : g' 212 = rowsR.eval E) (h213 : g' 213 = blkR.eval E)
    (h214 : g' 214 = logR.eval E) :
    ∃ L, RowsAt a L g' ∧ ∀ v, lf.conds.contains (pastR, v) = true → (v = false ↔ Past3 a L) := by
  obtain ⟨hn, hs⟩ := blocks_len h hB.base
  obtain ⟨l, hl⟩ : ∃ l, nStepsLog a.blocks.size = l := ⟨_, rfl⟩
  obtain ⟨-, l2, l3, l4⟩ := nStepsLog_val hs
  rw [hl] at l2 l3 l4
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rows_eval (E := E) (by rw [hv]; exact hn) hs hl
  obtain ⟨t, ht⟩ : ∃ t, a.stackLayout.taus.getD opKeccak 0 = t := ⟨_, rfl⟩
  have hst : stepsOf a = 2 ^ t := by rw [← ht]; rfl
  rw [hst] at h58
  have hl58 : t ≤ 58 := exp58 h58
  have p57 : 2 ^ l ≤ 2 ^ 57 := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_succ 1)) l3
  have e7 : (Sym.bin .shl .W64 (.lit 50) (.var 93)).eval E = BitVec.ofNat 64 (50 * 2 ^ t) :=
      fifty_eval (by rw [hv, ← ht]; exact hB.log) hl58
  have e8 : (Sym.bin .shl .W64 (.lit 50) (.var 93)).eval E = (Sym.bin .shl .W64 (.lit 50) (.un .neg .W64 clzR)).eval
      E := eq_of_cond hc c1
  have e9 : (Sym.var 29).eval E = (Sym.load 1 240 8).eval E := eq_of_cond hc c2
  have e10 : (Sym.var 29).eval E = g 29 := congrFun hv 29
  rw [e7, e6] at e8
  have hst2 : stepsOf a = 2 ^ l := hst.trans (fifty_inj h58 p57 e8)
  refine ⟨l, ⟨hl, l2, l3, l4, hst2, he.trans hn, ?_, h212.trans e3, h213.trans e4, h214.trans e2, ?_⟩, fun v hcv ↦ ?_⟩
  · rw [h205, he, ← e9, e10]
  · have e := (hn.symm.trans e10.symm).trans (e9.trans h240)
    have e' := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk64] at e'
  · have h1 := mem_of_allOf hc (List.contains_iff_mem.1 hcv)
    have h2 : (!CmpOp.apply .ult .W64 (nBlk.eval E) (blkR.eval E)) = v := h1
    exact past_cmp e5 e4 hs p57 h2

end

end

end ProverAsm.Layout.X64.Build.S3
