module

public import ProverAsm.Layout.X64.Build.Back.EndPost
public import ProverAsm.Layout.X64.Build.S3.PadRun
import ProverAsm.Contract.Prove.HoldWarm

/-!
# The build's return (2656) (x86-64): `BuildPostRt32`

- `end_witness`: the `Witness` holds the model's `build`, when that is a witness.
- `end_gpow`: `g_pow`'s `TABLES` is as at the start.
- `end_post`: **the build's result** from the facts at the stop, for a memory of `2^κ` cells.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

public section

/-- Two steps from a base. -/
theorem at_at (x : BitVec 64) (i j : Nat) : ProverAsm.Statement.at' (ProverAsm.Statement.at' x i) j = off x (i + j) :=
    add_ofNat_add x i j

/-- A word as a number of the statement's. -/
theorem nat8 {d : DataMem} {x : BitVec 64} {v : BitVec 64} (h : WordAt d x 8 v.toNat) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d x 8 v.toNat :=
  ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt h (v.isLt.trans_eq (by decide))

/-- A literal word as a number of the statement's. -/
theorem natL {d : DataMem} {x : BitVec 64} {v : Nat} (h : WordAt d x 8 v) (hv : v < 256 ^ 8) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d x 8 v :=
  ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt h hv

/-- A buffer whose slots hold `xs`, as the statement's slice. -/
theorem slice_of {d : DataMem} {p : BitVec 64} {xs : Array K} (hp : p ≠ 0 ∧ p.toNat % 8 = 0)
    (hw : NoWrap p (8 * xs.size))
    (hk : ∀ (i : Nat) (hi : i < xs.size), KsAt d (off p (8 * i)) [xs[i]]) :
    ProverAsm.Statement.SliceAt 8 8 (ProverAsm.Statement.KAt fun _ ↦ True) d p.toNat xs.toList := by
  refine ⟨fun h0 ↦ hp.1 (BitVec.eq_of_toNat_eq h0), hp.2, hw, fun i hi ↦ ?_⟩
  have hi : i < xs.size := hi
  have := Jobs.Counters.KsAt.wordAt (hk i hi) (c := 0) Nat.one_pos
  rw [show 8 * 0 = 0 from rfl, show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x from fun x ↦ BitVec.add_zero x] at this
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact nat8 this

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
      {q : BitVec 64}

omit [Host] in
/-- The words' `Vec`s: an array of `Vec`s whose buffers hold `xs`. -/
theorem vecs_of {d : DataMem} {x : BitVec 64} {k n : Nat} {ps : Nat → BitVec 64} {xs : Array (Array K)}
    (hk : xs.size = k)
    (hx : x ≠ 0 ∧ x.toNat % 8 = 0) (hw : NoWrap x (24 * k)) (hv : ∀ w < k, VecX d (off x (24 * w)) (ps w) n)
    (hs : ∀ (w : Nat) (hw : w < xs.size), xs[w].size = n ∧ NoWrap (ps w) (8 * n) ∧ ∀ (i : Nat) (hi : i < xs[w].size),
    KsAt d (off (ps w) (8 * i))
      [xs[w][i]]) :
    ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.VecKAt fun _ ↦ True) d x.toNat (xs.toList.map (·.toList)) :=
        by
  subst hk
  refine ⟨fun h0 ↦ hx.1 (BitVec.eq_of_toNat_eq h0), hx.2, by rw [List.length_map]; exact hw, fun i hi ↦ ?_⟩
  have hi : i < xs.size := by simpa using hi
  rw [List.getElem_map, Array.getElem_toList, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨⟨cap, h0, h1, h2, h3, h4, h5, h6⟩, -⟩ := hv i hi
  obtain ⟨s1, s2, s3⟩ := hs i hi
  have back : ∀ {y : BitVec 64} {v : Nat}, UsizeAt d y v → ProverAsm.Statement.NatAt (fun _ ↦ True) d y 8 v := fun h ↦
    ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt (ProverAsm.Bus.X64.wordAt_of_usizeAt h) (h.1.trans_eq (by decide))
  rw [← s1] at h2 h3 s2
  exact ⟨cap, (ps i).toNat, back h0, back h1, back h2, h3, h4, slice_of ⟨h5, h6⟩ s2 s3⟩

/-- **The `Witness`** holds the model's `build`, when that is a witness. -/
theorem end_witness (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {κ : Nat}
    (hκ : a.mem.len = 2 ^ κ)
    (hA : AtT cd m0 c2656 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g st) {w : StackWitness}
    (hw : ProverAsm.Model.Witness.Columns.build 1 a.fill a.run a.stackLayout = some w) :
    ProverAsm.Statement.WitnessAt (fun _ ↦ True) st.data.dmem (frameAt m0 1824) w.q.toList
        (w.words.toList.map (·.toList))
      (w.inputs.toList.map (·.toList))
      (fun d p ↦ LayoutAt d p a.layout) a.mem.len.log2 (nStepsLog a.trace.keccak.size) keccakDepth
          a.trace.keccak.size := by
  have hlay := (end_layout h hS8 hA).2
  obtain ⟨fr, l, σ, hp, HE, -, -⟩ := hA.p
  obtain ⟨wins, b, ba, hM, -, hb⟩ := HE.ex
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := model_len hM (winsB a wins)
  obtain ⟨m1, m2, m3⟩ := model_build HE.qlen hM hw
  obtain ⟨q1, q2⟩ := slots_mapM m1
  obtain ⟨w1, w2⟩ := words_mapM m2
  obtain ⟨v1, v2⟩ := words_mapM m3
  have hst : 0 < stepsOf a := Nat.two_pow_pos _
  have nw : ∀ x ∈ blocksW g ba (bcF a (winsB a wins) b), 0 < x.2 → NoWrap x.1 x.2 := fun x hx h0 ↦
      (hb.fresh x hx h0).2.2.2.1
  have p20 : (Sym.ptr rD 0).eval (c2656.envAt cd g st.data) = g 98 := BitVec.add_zero _
  have p21 : (Sym.ptr (rD + 1) 0).eval (c2656.envAt cd g st.data) = g 99 := BitVec.add_zero _
  have b36 : ∀ k < 36, NoWrap (ba.words k) (8 * stepsOf a) := fun k hk ↦
    nw (ba.words k, 8 * stepsOf a) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), by rw [l3 k hk]⟩))))) (by show 0 < 8 * _; omega)
  have b27 : ∀ k < 27, NoWrap (ba.inputs k) (8 * stepsOf a) := fun k hk ↦
    nw (ba.inputs k, 8 * stepsOf a) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), by rw [l5 k hk]⟩)))) (by show 0 < 8 * _; omega)
  have eq : w.q.size = (g 94).toNat := q1.trans l1
  -- the numbers
  have h24 : g 24 = BitVec.ofNat 64 (2 ^ κ) := by
    rw [HE.base.2.2.2.2.1 24 (by decide) (by decide), ← hκ]
    exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt h.args.1.1.2.1)
  have hκ64 : κ < 64 := by
    have : a.mem.len < 2 ^ 64 := h.args.1.1.2.1.1
    rw [hκ] at this
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
  have n100 : (g 100).toNat = a.mem.len.log2 := by
    rw [HE.mlog, h24, ProverAsm.Commit.X64.Keep.ctz_pow hκ64, hκ, Nat.log2_two_pow, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have n214 : (g 214).toNat = nStepsLog a.trace.keccak.size := by
    rw [HE.rows, BitVec.toNat_ofNat]
    have := (g 94).isLt
    have := Nat.lt_two_pow_self (n := nStepsLog a.trace.keccak.size)
    exact Nat.mod_eq_of_lt (by omega)
  have n29 : (g 29).toNat = a.trace.keccak.size := by
    obtain ⟨e1, e2⟩ := ProverAsm.Layout.X64.Build.S3.blocks_len h HE.base
    rw [e1, BitVec.toNat_ofNat, ← l6]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨(g 94).toNat, (g 95).toNat, ?_, nat8 (wit_word hA (k := 8) (v := .var 95) (by decide +kernel)), ?_, ?_, ?_,
      ?_⟩,
    ⟨36, (g 98).toNat, natL (v := 36) (wit_word hA (k := 24) (v := .lit 36) (by decide +kernel)) (by decide), ?_, ?_,
        ?_, by decide, ?_⟩,
    ⟨27, (g 99).toNat, natL (v := 27) (wit_word hA (k := 48) (v := .lit 27) (by decide +kernel)) (by decide), ?_, ?_,
        ?_, by decide, ?_⟩, hlay, ?_,
      ?_, ?_, ?_⟩
  · have := nat8 (wit_word hA (k := 0) (v := .var 94) (by decide +kernel))
    rw [off_zero] at this
    exact this
  · rw [Array.length_toList, eq]
    exact nat8 (wit_word hA (k := 16) (v := .var 94) (by decide +kernel))
  · rw [Array.length_toList, eq]
  · have hq := nw (ba.q, 8 * (g 94).toNat) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (by rw [l1]; exact List.mem_cons_self))))
      (by show 0 < 8 * _; omega)
    have hlv := hb.fresh (ba.q, 8 * (g 94).toNat) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (by rw [l1]; exact List.mem_cons_self))))
      (by show 0 < 8 * _; omega)
    have := (HE.past.rt.1.2.1.2.2 _ hlv.1).2.2.2.1
    simp only at this
    omega
  · refine slice_of (HE.addrs 95 (by decide)) ?_ fun i hi ↦ ?_
    · rw [eq, ← hb.q]
      exact nw (ba.q, 8 * (g 94).toNat) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (by rw [l1]; exact List.mem_cons_self))))
        (by show 0 < 8 * _; omega)
    · rw [← hb.q]
      exact hb.bufs.1 i _ (q2 i hi)
  · rw [← p20, at_at]
    exact nat8 (wit_word hA (k := 32) (v := .ptr rD 0) (by decide +kernel))
  · rw [List.length_map, Array.length_toList, w1, l2, at_at]
    exact natL (v := 36) (wit_word hA (k := 40) (v := .lit 36) (by decide +kernel)) (by decide)
  · rw [List.length_map, Array.length_toList, w1, l2]
  · refine vecs_of (n := stepsOf a) (ps := ba.words) (w1.trans l2) (HE.addrs 98 (by decide))
      (nw (g 98, 864) List.mem_cons_self (Nat.succ_pos _))
      hb.words
      fun k hk ↦ ?_
    have hk' : k < 36 := by omega
    obtain ⟨u1, u2⟩ := w2 k hk
    exact ⟨u1.trans (l3 k hk'), b36 k hk', fun i hi ↦ hb.bufs.2.1 k i _ (u2 i hi)⟩
  · rw [← p21, at_at]
    exact nat8 (wit_word hA (k := 56) (v := .ptr (rD + 1) 0) (by decide +kernel))
  · rw [List.length_map, Array.length_toList, v1, l4, at_at]
    exact natL (v := 27) (wit_word hA (k := 64) (v := .lit 27) (by decide +kernel)) (by decide)
  · rw [List.length_map, Array.length_toList, v1, l4]
  · refine vecs_of (n := stepsOf a) (ps := ba.inputs) (v1.trans l4) (HE.addrs 99 (by decide))
      (nw (g 99, 648) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.succ_pos _)) hb.inputs fun k hk ↦ ?_
    have hk' : k < 27 := by omega
    obtain ⟨u1, u2⟩ := v2 k hk
    exact ⟨u1.trans (l5 k hk'), b27 k hk', fun i hi ↦ hb.bufs.2.2 k i _ (u2 i hi)⟩
  · rw [← n100]
    exact nat8 (wit_word hA (k := 280) (v := .var 100) (by decide +kernel))
  · rw [← n214]
    exact nat8 (wit_word hA (k := 288) (v := .var 214) (by decide +kernel))
  · exact natL (v := 12) (wit_word hA (k := 296) (v := .lit 12) (by decide +kernel)) (by decide)
  · rw [← n29]
    exact nat8 (wit_word hA (k := 304) (v := .var 29) (by decide +kernel))

/-- `TABLES`' bytes are as at the start. -/
theorem gpow_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {d : MachineData}
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d) {i : Nat}
    (hi : i < 56) :
    d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64
        i) := by
  have hT := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq : TabB (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := inR _ hi
  obtain ⟨hm, hn⟩ := tab_firm h hq
  refine byte_same h hS8 P hm (fun ho ↦ hn (.inl (.inl ho))) (Fragment.not_scratchRet_of_offStack h.rtPre.1 hT hq)
    (fun hx ↦ (pool_firm h (late_bytes hx) hm).2 hq) (fun hx ↦ h.scratchTables hx hq)
    (fun hx ↦ hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_cons_self, hx⟩)
    (fun hx ↦ hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _))))), hx⟩)
    fun ⟨b, hb, hx⟩ ↦ hTr _ ⟨_, List.mem_singleton_self _, hq⟩ ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _
      (List.mem_append_right _ (f1 _ hb)))), hx⟩

/-- A buffer of `TABLES`: a live block of the start, of `2^16` words or more. -/
theorem gp_block (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {b : BitVec 64 × Nat}
    (hb : b ∈ gPowBlocks m0.dmem) :
    b ∈ σ0.live ∧ 8 * 2 ^ 16 ≤ b.2 ∧ InRange b.1 b.2 b.1 := by
  obtain ⟨-, -, -, -, hst⟩ := h.gpow
  have h0 := h.tablesBuilt
  rw [ProverAsm.Contract.Prove.EntryImage.gPowBlocks_built h0] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  rcases hst with h3 | ⟨-, hv⟩
  · have e := h3.2.symm.trans h0
    cases e
  obtain ⟨bf, cp, hc, hp, -, hle, hlv, -⟩ := hv k (List.mem_range.1 hk)
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
  have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  dsimp only
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨hlv, by omega, ?_⟩
  unfold InRange
  rw [BitVec.sub_self]
  show 0 < _
  omega

/-- **Where `TABLES`' buffers are at the stop**: off the pool, the workers' lines, the trace's blocks and the stack. -/
theorem end_tabs (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0)
    (f1 : ∀ b ∈ fr, b ∈ a.taken) (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦
    False) σ d) :
    TablesApart S T wp { sc with lines := l } (traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56)) d := by
  have hO := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e : gPowBlocks d.dmem = gPowBlocks m0.dmem := ProverAsm.Contract.Prove.EntryImage.gPowBlocks_same fun i hi ↦
      gpow_same h hS8 f1 P hi
  refine ⟨fun b hb he ↦ ?_, fun b hb i hi ↦ ?_, fun b hb hx ↦ ?_, fun q ⟨b, hb, hq⟩ ↦ ?_⟩ <;> rw [e] at hb <;>
      obtain ⟨g1, g2, g3⟩ := gp_block h hb
  · by_cases hT : 2 ≤ T
    · refine h.gbPool b hb _ g3 (.inl ⟨hT, .inr (.inl ?_)⟩)
      rw [he] at g3 ⊢
      exact g3
    · rw [he] at g2
      have : workerBytes * T ≤ 24 * 1 := Nat.mul_le_mul_left 24 (by omega)
      simp only at g2
      omega
  · refine P.live_ne h g1 (fun hx ↦ ?_) (fun hx ↦ ?_) hi
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
      exact h.scratchGPow ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, he ▸ g3⟩
          ⟨b, hb, g3⟩
    · exact hB _ ⟨b, hb, g3⟩ ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _
        (List.mem_append_right _ (f1 _ hx))))), g3⟩
  · exact hB _ ⟨b, hb, g3⟩ ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx))), g3⟩
  · have e2 : scratchRet d S q ↔ scratchRet m0 S q := by unfold scratchRet; rw [hrsp]
    rw [e2]
    exact Fragment.not_scratchRet_of_offStack h.rtPre.1 (hO b hb) hq

/-- **`g_pow`'s `TABLES`** at the stop. -/
theorem end_gpow (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {d : MachineData}
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d) :
    GPowTablesAt σ d.dmem := by
  have hO := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have itm : ∀ {rs rs' : List (BitVec 64 × Nat)}, (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ rs ++ rs' := fun {_ _} ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))))
  have tkm : ∀ {b} {rs rs' : List (BitVec 64 × Nat)}, b ∈ fr → b ∈ buildReads proveBuildLoc m0 ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ rs ++ rs' := fun {_ _ _} hb ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (f1 _ hb)))
  refine ProverAsm.Contract.Prove.EntryImage.gPowTables_carry h.gpow (fun i hi ho ↦ ?_) (fun i hi ↦ ?_) (fun b hb hl ↦
      ?_) fun b hb hl q hq ↦ ?_
  · exact (tab_firm h (inR _ hi)).2 (loose_mono f1 (P.own _ ho))
  · exact gpow_same h hS8 f1 P hi
  · have hla := h.rtPre.2.2.1.2.2 b hl
    have h0 : InRange b.1 b.2 b.1 := by
      have := hla.2.2.2.2.1
      simp [InRange, this]
    rcases P.live_or hl with hy | hy | hy
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 hy
      exact absurd ⟨b, hb, h0⟩ (h.scratchGPow ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩,
          he ▸ h0⟩)
    · exact absurd ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (tkm hy)), h0⟩ (hB _ ⟨b, hb, h0⟩)
    · exact hy
  · have hla := h.rtPre.2.2.1
    refine byte_same h hS8 P (BarFix.mapped (hla.2.2 b hl).1 hq) (fun ho ↦ ?_) (Fragment.not_scratchRet_of_offStack
        h.rtPre.1 (hO b hb) hq)
      (h.gbPool b hb q hq) (fun hx ↦ h.scratchGPow hx ⟨b, hb, hq⟩) (fun hx ↦ hB _ ⟨b, hb, hq⟩ ⟨_, List.mem_cons_self,
          hx⟩)
      (fun hx ↦ hB _ ⟨b, hb, hq⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ itm), hx⟩)
      fun ⟨y, hy, hx⟩ ↦ hB _ ⟨b, hb, hq⟩ ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ (tkm hy)), hx⟩
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact hla.1 b hl i hi ho

/-- **The build's result**, from the facts at the stop with every block of `a.taken` back, for a memory of `2^κ` cells.
-/
theorem end_post (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {κ : Nat}
    (hκ : a.mem.len = 2 ^ κ)
    (hA : AtT cd m0 c2656 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g st) :
    BuildPostRt32 rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 st.data := by
  have hrsp : rspOf st.data = rspOf m0 := D2.rsp_cut hA rfl (by decide +kernel)
  obtain ⟨hsl, hrg⟩ := end_slots h hA
  obtain ⟨hly, -⟩ := end_layout h hS8 hA
  have hwit := fun w ↦ end_witness h hS8 hκ hA (w := w)
  obtain ⟨fr, l, σ, hp, HE, -, hmv⟩ := id hA.p
  obtain ⟨f1, -, -⟩ := rem_facts h hp
  have hP := HE.past
  obtain ⟨t1, t2, t3, t4⟩ := end_trace h hS8 hrsp f1 hP hmv
  obtain ⟨wins, b, ba, hM, hln, hb⟩ := HE.ex
  have hbl := end_blocks hA rfl rfl hM hb
  -- the counts' buffer is the execution's
  have tw : ProverAsm.Runtime.wordOf st.data.dmem (off (off (proveBuildLoc.trace m0) 192) 8) 8 =
      ProverAsm.Runtime.wordOf m0.dmem (off (off (off (proveBuildLoc.exec m0) 56) 192) 8) 8 := by
    refine wordOf_move fun i hi ↦ ?_
    have e1 : off (off (proveBuildLoc.trace m0) 192) 8 + BitVec.ofNat 64 i =
        rspOf m0 + BitVec.ofNat 64 (480 + (256 + i)) := by
      show off (off (off (rspOf m0) 536) 192) 8 + BitVec.ofNat 64 i = _
      rw [off_off, off_off, off, add_ofNat_add, show 536 + 192 + 8 + i = 480 + (256 + i) by omega]
    have e2 : off (off (off (proveBuildLoc.exec m0) 56) 192) 8 + BitVec.ofNat 64 i =
        proveBuildLoc.exec m0 + BitVec.ofNat 64 (256 + i) := by
      rw [off_off, off_off, off, add_ofNat_add]
    rw [e1, e2, hmv _ (by omega)]
  refine ⟨σ, 1, by decide, hrsp, HE.base.1, hrg, hsl, ⟨l, hP.rt, fun x hx ↦ hln x (hbl x hx).1, ?_⟩,
    fun q hq hm ↦ hP.kept q (fun hx ↦ hq (loose_mono f1 hx)) hm, ?_, end_gpow h hS8 f1 hP, fun q hq ↦ ?_,
    fun x hx ↦ fresh_post h hS8 hP.rt.1.2.1 (hb.fresh x (hbl x hx).1 (hbl x hx).2),
    ⟨t1, tw⟩, t2, hly, t3, t4, fun w hw ↦
        hwit w hw⟩
  · rw [show traceBlocks st.data.dmem (proveBuildLoc.trace m0) = _ from t2]
    exact end_tabs h hS8 hrsp f1 hP
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have := hA.m.known (⟨4, 0, 1, .lit 0⟩ : Write) (by decide +kernel) i hi
    rw [show (c2656.envAt cd g st.data).base 4 = tb + addrOf inTaskDtpoffLabel from HE.base.2.2.2.1,
        Nat.zero_add] at this
    refine this.trans ?_
    obtain rfl : i = 0 := by omega
    rfl
  · by_cases hf : Fragment.InFrag m0 2888 q
    · have hq1 := h.frame.inFrag_iff.1 hf
      have hrs := h.rtPre.1.1
      have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
      by_cases hlt : q.toNat < (rspOf m0).toNat
      · refine absurd (.inl (.inl ?_)) hq
        unfold scratch
        rw [Sym.inRange_iff (by rw [Fragment.sub_toNat hrs]; omega), Fragment.sub_toNat hrs]
        omega
      · -- the caller's word at `472(%rsp)`
        have hfa : ∀ {o n : Nat}, o + n ≤ 2888 ∧ 0 < n → (InRange (frameAt m0 o) n q ↔ (rspOf m0).toNat + o ≤ q.toNat ∧
            q.toNat <
          (rspOf m0).toNat + o + n) :=
          fun {o n} ho ↦ by
            have e : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
            rw [Sym.inRange_iff (by rw [e]; omega), e]
        have hn1 : ¬ InRange (frameAt m0 0) 472 q := fun hx ↦
            hq (.inr (.inr (.inl ⟨(frameAt m0 0, 472), by simp [proveBuildLoc], hx⟩)))
        have hn2 : ¬ InRange (frameAt m0 480) 2408 q := fun hx ↦
            hq (.inr (.inr (.inl ⟨(frameAt m0 480, 2408), by simp [proveBuildLoc], hx⟩)))
        rw [hfa (by decide)] at hn1 hn2
        have hin : InRange (frameAt m0 472) 8 q := (hfa (by decide)).2 (by omega)
        obtain ⟨i, hi, rfl⟩ := inRange_eq hin
        have m2 : WordAt m0.dmem (frameAt m0 472) 8 (wordOf m0.dmem (frameAt m0 472) 8) := by
          refine ⟨fun k hk ↦ ?_, rfl⟩
          rw [frameAt, off, add_ofNat_add]
          exact h.frame.2.2.1 _ (by omega)
        have w1 := end_word hA (o := 480) (v := .var 91) (by decide) (by decide +kernel)
        rw [show Sym.eval (c2656.envAt cd g st.data) (.var 91) = g 91 from rfl, HE.pub] at w1
        exact word_bytes w1 (ProverAsm.Runtime.LibcWitness.word8 m2 ▸ m2) hi
    · refine hP.same q ?_
      rintro (h1 | h1 | h1 | ⟨b, hb, h1⟩ | h1)
      · exact hq (.inl h1)
      · exact hf h1
      · exact hq (.inr (.inl h1))
      · exact hq (.inr (.inr (.inr ⟨b, f1 b hb, h1⟩)))
      · exact h1

end

end

#guard_axioms end_witness
#guard_axioms end_gpow
#guard_axioms end_post

end ProverAsm.Layout.X64.Build.Back
