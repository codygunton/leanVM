module

public import ProverAsm.Layout.X64.Build.Back.EndMove
public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Layout.X64.Build.Back.EndTrace
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.Cfg.CallFast
public import ProverAsm.Layout.X64.Build.S2BCuts
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Layout.X64.Build.D2.Site
public import ProverAsm.Runtime.LibcWitness.Site

/-!
# The build's return (2656) (x86-64): the caller's words, the `Witness`'s blocks, the trace

From the facts `EndM … []` at the stop: every block of `a.taken` is back.

- `end_word`: a word of the frame. `end_slots`: the slots that the caller reads later.
- `fresh_post`: a block that the build made is fresh. `end_tbs`: the trace's blocks at the start are live.
- `end_trace`: the moved trace, its blocks live, apart, off the runtime.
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

/-- Two memories that hold one word have the same bytes there. -/
theorem word_bytes {d d' : DataMem} {x x' : BitVec 64} {v : Nat} (h : WordAt d x 8 v) (h' : WordAt d' x' 8 v) {i : Nat}
    (hi : i < 8) :
    d.get? (x + BitVec.ofNat 64 i) = d'.get? (x' + BitVec.ofNat 64 i) := (h.byte hi).trans (h'.byte hi).symm

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
      {q : BitVec 64}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- A word of the frame at the stop. -/
theorem end_word (hA : AtT cd m0 c2656 P g st) {o : Nat} {v : Sym} (ho : 8 ≤ o) (hw : (⟨0, o, 8, v⟩ : Write) ∈
    c2656.words) :
    WordAt st.data.dmem (frameAt m0 (o - 8)) 8 (v.eval (c2656.envAt cd g st.data)).toNat := by
  have := D1.word_at hA hw (ProverAsm.Commit.X64.Keep.base0 hA rfl st.data) rfl
  rw [Fragment.fragBase_add m0 ho] at this
  exact this

/-- **The slots that the caller reads later.** -/
theorem end_slots (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hA : AtT cd m0 c2656
    (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 []) g st) :
    SlotsAt (proveBuildLoc.slots m0) st.data.dmem ∧ RegsAt proveBuildLoc.regs m0 st.data := by
  obtain ⟨fr, l, σ, -, HE, hw, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, e7, e8⟩ := h.args.1
  have r : ∀ r : Reg64, g r.idx = reg m0 r := hA.fixed.regs
  have h25 : g 25 = BitVec.ofNat 64 a.cycles := by
    rw [HE.base.2.2.2.2.1 25 (by decide) (by decide)]
    exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt e7)
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [proveBuildLoc, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← r .r13]
      exact end_word hA (o := 144) (v := .var 13) (by decide) (by decide +kernel)
    · rw [← r .r12]
      exact end_word hA (o := 232) (v := .var 12) (by decide) (by decide +kernel)
    · have := end_word hA (o := 456) (v := .var 271) (by decide) (by decide +kernel)
      rw [show Sym.eval (c2656.envAt cd g st.data) (.var 271) = g 271 from rfl, hw.used, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt e8.1] at this
      rw [show wordOf m0.dmem (off (BitVec.ofNat 64 (frameWord m0 192)) 288) 8 = a.memUsed from
          (ProverAsm.Bus.X64.wordAt_of_usizeAt e8).2]
      exact this
    · exact end_word hA (o := 928) (v := .lit 9223372036854775800) (by decide) (by decide +kernel)
    · rw [← r .rbp]
      exact end_word hA (o := 1704) (v := .var 7) (by decide) (by decide +kernel)
    · rw [← r .r14]
      exact end_word hA (o := 1824) (v := .var 14) (by decide) (by decide +kernel)
    · have := end_word hA (o := 2160) (v := .var 25) (by decide) (by decide +kernel)
      rw [show Sym.eval (c2656.envAt cd g st.data) (.var 25) = g 25 from rfl, h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
          e7.1] at this
      rw [show wordOf m0.dmem (off (BitVec.ofNat 64 (frameWord m0 192)) 280) 8 = a.cycles from
          (ProverAsm.Bus.X64.wordAt_of_usizeAt e7).2]
      exact this
  · obtain rfl := List.mem_singleton.1 hs
    exact (hA.m.regs _ _ (show c2656.S.reg .rbp = some progS by decide +kernel)).trans (r .r12)

/-- A block of the build is fresh for the caller. -/
theorem fresh_post (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {d : MachineData}
    (hla : LiveApart σ d.dmem)
    {x : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 x d) : Fresh S σ0 σ m0 d x.1 x.2 :=
  ⟨⟨hf.2.2.1, hf.2.2.2.1, fun i hi ↦ ⟨(hf.2.2.2.2 i hi).imp_right .inl, hla.1 _ hf.1 i hi,
    (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
    (hf.2.2.2.2 i hi))).2.2⟩⟩, hf.1, hf.2.1⟩

/-- **The trace's blocks**: as at the start, live, off the runtime. -/
theorem end_tbs (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {d : MachineData}
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {b : BitVec 64 × Nat}
    (hb : b ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56)) :
    b ∈ σ.live ∧ (∀ q, InRange b.1 b.2 q → d.dmem.get? q = m0.dmem.get? q ∧ ¬ σ.own q) := by
  have hr : b ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
    (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_right _ hb
  have hl0 : b ∈ σ0.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_right _ hb)
  have hla := h.rtPre.2.2.1.2.2 b hl0
  have hpw := (List.pairwise_append.1 h.front_pw).2.2
  have nw : ∀ {x}, x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken →
      NoWrap x.1 x.2 := fun hx ↦
    (h.entry (List.mem_append_left _ (List.mem_append_left _ hx))).1.1
  have off1 : ∀ {q x}, InRange b.1 b.2 q → x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      a.taken → ¬ InRange x.1 x.2 q :=
    fun hq hx hin ↦ Fragment.not_apart (nw hx) hla.2.1 hin hq (hpw _ hx b hb)
  have nfr : ∀ {q}, InRange b.1 b.2 q → ¬ InRegions fr q := fun hq ⟨x, hx, hin⟩ ↦
      off1 hq (List.mem_append_right _ (f1 x hx)) hin
  have nl : ∀ {q}, InRange b.1 b.2 q → ¬ LooseF σ0 T sc fr m0 q := fun {q} hq ↦ by
    obtain ⟨o1, -, -, o4, -⟩ := arg_byte h hr hq
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | h1)
    · exact o1 h1
    · exact unm_none h1 (BarFix.mapped hla.1 hq)
    · exact o4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact nfr hq h1
  have h0 : InRange b.1 b.2 b.1 := by
    have := hla.2.2.2.2.1
    simp [InRange, this]
  refine ⟨?_, fun q hq ↦ ⟨arg_same h hS8 P hr hq (BarFix.mapped hla.1 hq) (nfr hq) ?_, fun ho ↦ nl hq (P.own q ho)⟩⟩
  · rcases P.live_or hl0 with hy | hy | hy
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 hy
      refine absurd ?_ (nl h0)
      exact .inl (.inr (.inr ⟨i, List.mem_range.1 hi, by rw [show lineBlock (sc.lines i) = b from he]; exact h0⟩))
    · exact absurd ⟨b, hy, h0⟩ (nfr h0)
    · exact hy
  · have hit : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)]
      ++ a.taken :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    exact off1 (x := (tb + addrOf inTaskDtpoffLabel, 1)) hq hit

/-- **The moved trace.** -/
theorem end_trace (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0)
    (f1 : ∀ b ∈ fr, b ∈ a.taken) (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦
    False) σ d)
    (hmv : ∀ i < 296, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 (480 + i)) = m0.dmem.get? (proveBuildLoc.exec m0 +
    BitVec.ofNat 64 i)) :
    TraceAt d.dmem (frameAt m0 536) a.trace a.bytecodeCount a.counts ∧
      traceBlocks d.dmem (frameAt m0 536) = traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ∧
      (∀ b ∈ traceBlocks d.dmem (frameAt m0 536), b ∈ σ.live) ∧ Regions σ d S ((frameAt m0 536, 224) :: traceBlocks
          d.dmem (frameAt m0 536)) := by
  have hE := execAt_mapped h.args.1
  have hfr : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hF : (frameAt m0 536).toNat = (rspOf m0).toNat + 536 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨t1, t2⟩ := TraceAt.congr h.args.1.2.2.2.2.2.1 (d' := d.dmem) fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
      rw [off, add_ofNat_add]
      exact exec_same h hS8 f1 P (by omega)
    · exact ((end_tbs h hS8 f1 P hb).2 q hq).1
  have hby : BytesAt d.dmem (frameAt m0 536) (NativeRustcX64.bytesOf d.dmem (off (proveBuildLoc.exec m0) 56) 224) :=
      fun i hi ↦ by
    have hi : i < 224 := by simpa [NativeRustcX64.bytesOf] using hi
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [off, add_ofNat_add, exec_same h hS8 f1 P (by omega), frameAt, off, add_ofNat_add, show 536 + i = 480 + (56 + i)
        by omega, hmv _ (by omega)]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hE (56 + i) (by omega))
    rw [hx]
    rfl
  obtain ⟨u1, u2⟩ := trace_move hby (by unfold NoWrap; omega) t1
  have e := u2.trans t2
  have fin : ∀ {q}, InRange (frameAt m0 536) 224 q → InRange (rspOf m0) 2888 q ∧ Fragment.InFrag m0 2888 q :=
      fun {q} hq ↦ by
    rw [Sym.inRange_iff (by rw [hF]; omega), hF] at hq
    exact ⟨(frame_iff h).2 (by omega), h.frame.inFrag_iff.2 (by omega)⟩
  have hrs : ∀ {b}, b ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) → b ∈ buildReads proveBuildLoc m0 ++
    [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      a.taken ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) := fun hb ↦ List.mem_append_right _ hb
  have hst := h.rtPre.1.1
  rw [e]
  refine ⟨u1, rfl, fun b hb ↦ (end_tbs h hS8 f1 P hb).1, fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦
      ?_, (List.pairwise_append.1 h.front_pw).2.1⟩⟩
  · unfold OffStack
    rw [hrsp]
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨⟨by show (frameAt m0 536).toNat + 224 ≤ 2 ^ 64; omega, .inr ?_⟩, fun i hi ↦
        (P.inFrag h hS8 (fin (inR _ hi)).2).1,
        GotApart.of_bytes fun q hq ↦ (P.inFrag h hS8 (fin hq).2).2.1⟩
      show (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ (frameAt m0 536).toNat
      rw [Fragment.sub_toNat hst]
      omega
    · obtain ⟨h1, -, h3⟩ := h.entry (List.mem_append_left _ (hrs hr))
      exact ⟨h1, fun i hi ↦ ((end_tbs h hS8 f1 P hr).2 _ (inR _ hi)).2, h3⟩
  · have hb0 : 0 < b.2 := (h.rtPre.2.2.1.2.2 b (h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_right _ hb))).2.2.2.2.1
    exact ProverX64V3Clmul.Trace.apart_of_not_inRange (Nat.succ_pos _) hb0 fun i hi hx ↦
        (arg_byte h (hrs hb) (inR _ hi)).2.2.2.2 (fin hx).1

end

end

#guard_axioms end_slots
#guard_axioms end_trace

end ProverAsm.Layout.X64.Build.Back
