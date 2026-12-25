module

public import ProverX64V3Clmul.Ntt.Gathered.Kit
public import ProverX64V3Clmul.Ntt.Gathered.PieceCall
public import ProverX64V3Clmul.Ntt.Gathered.Word
public import Elf.X64.Sym.Cfg.At2Reach

/-!
# `GatheredPass::run`'s task closure: from a loop's end to a cut

- `Ok.arrive`: a machine that a loop's proof left at the directive of cut `B`, its writes the calls' stack, the
  spill slots `sl`, the lines and the window, is at `B` with `A`'s ghosts: `B`'s words are words of `A` that the loop
  leaves alone (`segOk`, decided on the two cuts).
- `Bf l d a N`, `Ok.bf`: a buffer of `N` words in the lines; its bytes are apart from the window, the claim's stack and
  the GOT slots.
- `Ok.word`: a word of a cut in memory, `Ok.passWord` one of the pass.
- `Ok.drained`, `Ok.gathered`: the claim after a drain (the group's cells done), the buffer after a gather.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)

@[expose] public section

/-- A value of the ghosts alone. -/
def ghostOnly : Sym → Bool
  | .var _ | .lit _ | .label _ => true
  | .bin _ _ a b => ghostOnly a && ghostOnly b
  | _ => false

/-- **`B` is reached from `A` by a run that writes `sl`'s spill slots in the frame**: the same regions, `B`'s words
among `A`'s, off the calls' stack and the slots. -/
def segOk (A B : Cut2) (sl : List Nat) : Bool :=
  decide (A.rs = rsG) && decide (B.rs = rsG) && decide (B.ro = A.ro) && A.born.isEmpty && B.born.isEmpty &&
    decide (A.dirty = B.dirty) && B.dirty.contains (0, 0, 560) && decide (B.aliases = aliasesG) &&
    decide (B.labels = labsG) && B.bounds.isEmpty && B.vregs.isEmpty && sl.all (fun s ↦ decide (s + 64 ≤ 560)) &&
    B.words.all fun w ↦ decide (w ∈ A.words) && ghostOnly w.v &&
      (decide ((w.r = 2 ∨ w.r = 3) ∧ w.off + w.n ≤ 8) || (decide (w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 568) &&
        sl.all fun s ↦ decide (w.off + w.n ≤ s + 56 ∨ s + 64 ≤ w.off)))

/-- **A buffer of `N` words in the lines `l`.** -/
structure Bf (l : BitVec 64 × Nat) (d : DataMem) (a : BitVec 64) (N : Nat) : Prop where
  line : ∀ i < 8 * N, InRange (lineBlock l).1 (lineBlock l).2 (a + BitVec.ofNat 64 i)
  nw : NoWrap a (8 * N)
  map : Mapped d a (8 * N)

/-- RSP in the passes' body: `56` bytes into the frame. -/
def GCtx.F (x : GCtx) : BitVec 64 := x.fb + 56#64

end

public section

theorem ghostOnly_eval [Kraken.Labels] {env env' : Env} (hv : env.vars = env'.vars) :
    ∀ s : Sym, ghostOnly s = true → s.eval env = s.eval env'
  | .var i, _ => congrFun hv i
  | .lit _, _ => rfl
  | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [ghostOnly, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [ghostOnly_eval hv a h.1, ghostOnly_eval hv b h.2]
  | .reg _, h | .ptr _ _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .un _ _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [ghostOnly] at h

theorem toBytes_length (v : K) : v.toBytes.length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- A lane's bytes, moved. -/
theorem bytesAt_move {d d' : DataMem} {a a' : BitVec 64} {v : K} (h : BytesAt d a v.toBytes)
    (he : ∀ u < 8, d'.get? (a' + BitVec.ofNat 64 u) = d.get? (a + BitVec.ofNat 64 u)) : BytesAt d' a' v.toBytes :=
  fun j hj ↦ (he j (by rwa [toBytes_length] at hj)).trans (h j hj)

namespace GCtx

/-- No spill slot. -/
theorem nil_slots : ∀ s ∈ ([] : List Nat), s + 64 ≤ 560 := fun _ h ↦ absurd h List.not_mem_nil

section
variable [Host] {x : GCtx} (hx : x.Ok)
include hx

theorem Ok.F_toNat : x.F.toNat = (rspOf x.m0).toNat - 504 := by
  have := hx.frameByte (i := 56) (by decide); have := hx.S_le; have := hx.sc
  unfold F
  omega

/-- Byte `i` of the frame above RSP. -/
theorem Ok.F_add {i : Nat} (hi : i < 512) : x.F + BitVec.ofNat 64 i = x.fb + BitVec.ofNat 64 (56 + i) ∧
    (x.F + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 504 + i := by
  have e : x.F + BitVec.ofNat 64 i = x.fb + BitVec.ofNat 64 (56 + i) := NativeRustcX64.Sym.addr_add _ _ _
  have := hx.frameByte (i := 56 + i) (by omega); have := hx.S_le; have := hx.sc
  exact ⟨e, by rw [e]; omega⟩

/-- The callees' stack as an interval. -/
theorem Ok.callStk_iff {p : BitVec 64} :
    CallStk x.F x.Sc p ↔ (rspOf x.m0).toNat - 512 - x.Sc ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - 504 := by
  have hF := hx.F_toNat; have hS := hx.S_le; have hr := hx.rsp_lt; have hsc := hx.sc
  have e8 : (x.F - 8#64).toNat = x.F.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hSc : x.Sc % 2 ^ 64 = x.Sc := Nat.mod_eq_of_lt (by omega)
  have eS : (x.F - 8#64 - BitVec.ofNat 64 x.Sc).toNat = x.F.toNat - 8 - x.Sc := by
    rw [BitVec.toNat_sub, e8, BitVec.toNat_ofNat, hSc]; omega
  unfold CallStk
  rw [NativeRustcX64.Sym.inRange_iff (by omega)]
  omega

/-- **A loop's calls and spills** are on the claim's stack. -/
theorem Ok.stkB {sl : List Nat} (hsl : ∀ s ∈ sl, s + 64 ≤ 560) {p : BitVec 64} (h : StkB x.F x.Sc sl p) :
    scratch x.m0 x.S p := by
  have hS := hx.S_le; have hsc := hx.sc; have hr := hx.rsp_lt
  rw [hx.scratch_iff]
  rcases h with h | ⟨s, hs, h⟩
  · rw [hx.callStk_iff] at h; omega
  · have h1 := hsl s hs
    have e := (hx.F_add (i := s) (by omega)).2
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e] at h
    omega

/-- Such a byte is none of the lines' or the window's. -/
theorem Ok.scratch_win {p : BitVec 64} (h : scratch x.m0 x.S p) : ¬ InRange x.w (8 * x.len) p :=
  fun hw ↦ hx.win_stack hw (hx.scratch_ret h)

theorem Ok.line_scratch {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f)
    {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : ¬ scratchRet x.m0 x.S p :=
  fun hs ↦ hx.stack_rtMem hs (hx.line_rt h hp).1

/-- A byte of `memcpy`'s slot is outside the lines. -/
theorem Ok.line_got {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f)
    {i : Nat} (hi : i < 8) : ¬ InRange (lineBlock l).1 (lineBlock l).2 (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
  fun hp ↦ (hx.line_rt h hp).2.2 _ memcpy_mem _ hi (inRange_one.mpr rfl)

/-- **A buffer in the lines.** -/
theorem Ok.bf {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f) {o N : Nat}
    (hN : o + N ≤ 8 * len) : Bf l d.dmem (Commit.off l.1 (8 * o)) N := by
  obtain ⟨σ, -, hF, -⟩ := id h
  have hle : len ≤ l.2 := hF.2.2.2.1.2
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hline : ∀ i < 8 * N, InRange (lineBlock l).1 (lineBlock l).2 (Commit.off l.1 (8 * o) + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [off_add]
      exact inRange_add' (by show 8 * o + i < 64 * l.2; omega)
  refine ⟨hline, ?_, fun i hi ↦ (hx.line_rt h (hline i hi)).2.1⟩
  unfold NoWrap Commit.off
  by_cases hN0 : N = 0
  · have := (l.1 + BitVec.ofNat 64 (8 * o)).isLt; omega
  · rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega

/-- **A word of a cut**, in memory. -/
theorem Ok.word {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g) {o : Nat} {v : Sym}
    (hw : ⟨0, o + 56, 8, v⟩ ∈ A.words) (ho : o < 512) :
    Wd st.data.dmem (x.F + BitVec.ofNat 64 o) (v.eval (A.envAt k g st.data)) := fun i hi ↦ by
  have h := hA.m.known _ hw i hi
  rw [base_rsG hAr hg st.data (r := 0) rfl] at h
  rw [(hx.F_add ho).1, NativeRustcX64.Sym.addr_add, Nat.add_comm 56 o]
  exact h

omit hx in
/-- `memcpy`'s slot. -/
theorem gotWord {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g)
    (hw : ⟨2, 0, 8, .label "memcpy"⟩ ∈ A.words) :
    Wd st.data.dmem (gotAddr "memcpy") (Kraken.Labels.label! "memcpy").toBitVec := fun i hi ↦ by
  have h := hA.m.known _ hw i hi
  rw [base_rsG hAr hg st.data (r := 2) rfl, Nat.zero_add] at h
  exact h

/-- **A word of the pass**, in memory along the claim. -/
theorem Ok.passWord {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d) {o v : Nat} (hv : (o, v) ∈ gpassWords x.gp x.src x.stream) :
    Wd d.dmem (x.pass + BitVec.ofNat 64 o) (BitVec.ofNat 64 v) :=
  ProverAsm.Bus.X64.bytes_of_usizeAt ((hx.runG_inv h).1.2.2.2.2.2.1 _ hv)

/-- **From a loop's end to a cut.** -/
theorem Ok.arrive {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {sl : List Nat}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) (hrun : x.RunG D l len f st.data)
    (hs : segOk A B sl = true) (hpc : st'.pc = Host.addrOf (k + B.i)) (hk : Kept st.data.dmem st'.data.dmem)
    {R : BitVec 64 → Prop} (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ p, R p → StkB x.F x.Sc sl p ∨ InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.w (8 * x.len) p)
    (hrun' : x.RunG D' l len f st'.data)
    (hreg : ∀ p ∈ B.regs, reg st'.data p.1 = p.2.eval (B.envAt k g st'.data)) (hP : P' g st'.data) :
    At2 k x.m0 fsz x.Out NoH B P' g st' := by
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, and_assoc,
    Bool.or_eq_true, List.contains_iff_mem] at hs
  obtain ⟨hAr, hBr, hro, hAb, hBb, hdi, hd0, hBa, hBl, hBbd, hBv, hsl, hw⟩ := hs
  have hrA : (A.envAt k g st.data).regions = x.rsL := regions_rsG hAr hg
  have hrB : (B.envAt k g st'.data).regions = x.rsL := regions_rsG hBr hg
  have hfb := hx.fb_toNat; have hS := hx.S_le; have hsc := hx.sc; have hr := hx.rsp_lt
  refine hA.reach_drop (X := []) hpc (by rw [hAr, hBr, List.append_nil]) hro (fun r _ ↦ by rw [hAb, hBb])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk hso (fun a h ↦ ?_) (Cut2.match_of hreg (fun w hwB i hi ↦ ?_) (fun p hp ↦ ?_)
      (by rw [hBa]; exact aliases hBr hg (hx.runG_inv hrun')) (by rw [hBv]; exact fun _ h ↦ absurd h List.not_mem_nil)
      (by rw [hBbd]; exact fun _ h ↦ absurd h List.not_mem_nil)) hP
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h
    · exact .inl ⟨q, hdi ▸ hq, b, sz, by rw [hrB, ← hrA]; exact hb, h1, h2⟩
    · exact h.elim
    · rcases hR a h with h | h | h
      · have hs' := hx.stkB hsl h
        by_cases hf : InRange x.fb 568 a
        · rw [hx.frame_iff] at hf
          rw [hx.scratch_iff] at hs'
          exact .inl ⟨(0, 0, 560), hd0, x.fb, 568, by rw [hrB]; rfl, by dsimp only; omega, by dsimp only; omega⟩
        · exact .inr (.inr (hx.stack_out (hx.scratch_ret hs') hf))
      · exact .inr (.inr (hx.line_out hrun.rtIn h))
      · exact .inr (.inr (hx.win_out h))
  · obtain ⟨hwA, hgo, hor⟩ := hw w hwB
    have h0 := hA.m.known w hwA i hi
    have hbe : (B.envAt k g st'.data).base w.r = (A.envAt k g st.data).base w.r := by
      unfold Env.base; rw [hrA, hrB]
    show st'.data.dmem.get? ((B.envAt k g st'.data).base w.r + _) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g st'.data)) i)
    rw [hbe, ← ghostOnly_eval (env := A.envAt k g st.data) (env' := B.envAt k g st'.data) rfl w.v hgo, ← h0]
    refine hso _ fun hin ↦ ?_
    have hout : ∀ (b : BitVec 64) (n : Nat), x.rsL[w.r]? = some (b, n) → w.off + w.n ≤ n →
        (∀ j, j = w.off + i → ¬ StkB x.F x.Sc sl (b + BitVec.ofNat 64 j)) → False := fun b n hb hn hst ↦ by
      rw [base_rsG hAr hg st.data hb] at hin
      have hown := rsL_own hb (w.off + i) (by omega)
      rcases hR _ hin with h | h | h
      · exact hst _ rfl h
      · exact hx.line_out hrun.rtIn h hown
      · exact hx.win_out h hown
    rcases hor with ⟨h2 | h2, hn⟩ | ⟨hr0, h56, hn, hss⟩
    · exact hout (gotAddr "memcpy") 8 (by rw [h2]; rfl) hn fun j hj hst ↦
        hx.stack_got (hx.scratch_ret (hx.stkB hsl hst)) memcpy_mem (by omega : j < 8) rfl
    · exact hout (gotAddr "memset") 8 (by rw [h2]; rfl) hn fun j hj hst ↦
        hx.stack_got (hx.scratch_ret (hx.stkB hsl hst)) memset_mem (by omega : j < 8) rfl
    · refine hout x.fb 568 (by rw [hr0]; rfl) hn fun j hj hst ↦ ?_
      have hj' := (hx.frameByte (i := j) (by omega)).1
      rcases hst with hst | ⟨s, hs, hst⟩
      · rw [hx.callStk_iff, hj'] at hst; omega
      · have h1 := hsl s hs; have h2 := hss s hs
        have e := (hx.F_add (i := s) (by omega)).2
        rw [NativeRustcX64.Sym.inRange_iff (by omega), e, hj'] at hst
        omega
  · rw [hBl] at hp
    simp only [labsG, labsAt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact base_rsG hBr hg st'.data (r := 2) rfl
    · exact base_rsG hBr hg st'.data (r := 3) rfl
    · exact base_rsG hBr hg st'.data (r := 8) rfl

end

section
variable [Host] {x : GCtx} (hx : x.Ok) {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat}
  {d d' : MachineData} {row lane : Nat → Nat} {pc N : Nat} {a : BitVec 64} {sl : List Nat}
include hx

/-- The window's bytes are off a loop's calls and spills. -/
theorem Ok.win_stkB (hsl : ∀ s ∈ sl, s + 64 ≤ 560) :
    ∀ i < 8 * (x.gp.held * x.gp.numNtts), ¬ StkB x.F x.Sc sl (x.w + BitVec.ofNat 64 i) :=
  fun _ hi h ↦ hx.scratch_win (hx.stkB hsl h) (inRange_add' hi)

/-- A buffer's bytes are off the window. -/
theorem Ok.bf_win (h : RtIn x.scr d l len f) (hb : Bf l d.dmem a N) :
    ∀ i < 8 * N, ¬ InRange x.w (8 * (x.gp.held * x.gp.numNtts)) (a + BitVec.ofNat 64 i) :=
  fun i hi ↦ hx.line_win h (hb.line i hi)

/-- A buffer's bytes are off a loop's calls and spills. -/
theorem Ok.bf_stkB (h : RtIn x.scr d l len f) (hb : Bf l d.dmem a N) (hsl : ∀ s ∈ sl, s + 64 ≤ 560) :
    ∀ i < 8 * N, ¬ StkB x.F x.Sc sl (a + BitVec.ofNat 64 i) :=
  fun i hi hs ↦ hx.line_scratch h (hb.line i hi) (hx.scratch_ret (hx.stkB hsl hs))

omit [Host] hx in
/-- A byte of a piece of the window is the window's. -/
theorem win_piece (hpl : Placing x.gp (N * pc) row lane) (hR : Runs x.gp row lane pc N) {q : Nat} (hq : q < N)
    {p : BitVec 64} (hp : InRange (winPiece x.gp row lane x.w pc q) (8 * pc) p) : InRange x.w (8 * x.len) p := by
  obtain ⟨e, ht⟩ := inRange_base hp
  generalize (p - winPiece x.gp row lane x.w pc q).toNat = u at e ht
  rw [← e, winPiece_byte hR hq ht]
  have := hpl.ix_lt (piece_lt hq (show u / 8 < pc by omega))
  exact inRange_add' (by show _ < 8 * (x.gp.held * x.gp.numNtts); omega)

omit [Host] hx in
/-- A byte of a piece of a buffer is the lines'. -/
theorem _root_.ProverX64V3Clmul.Ntt.Gathered.Bf.piece {m : DataMem} (hb : Bf l m a (N * pc)) {q : Nat} (hq : q < N)
    {p : BitVec 64} (hp : InRange (bufPiece a pc q) (8 * pc) p) : InRange (lineBlock l).1 (lineBlock l).2 p := by
  obtain ⟨e, hu⟩ := inRange_base hp
  generalize (p - bufPiece a pc q).toNat = u at e hu
  have := piece_lt hq (show u / 8 < pc by omega)
  rw [← e, bufPiece, NativeRustcX64.Sym.addr_add]
  exact hb.line _ (by omega)

/-- **After a drain**: the group's cells done. -/
theorem Ok.drained (hrun : x.RunG D l len f d) (hpl : Placing x.gp (N * pc) row lane) (hR : Runs x.gp row lane pc N)
    (hLG : ∀ t < N * pc, BytesAt d.dmem (Commit.off a (8 * t)) (x.LG (row t) (lane t)).toBytes)
    (hD : ∀ i < x.gp.held, ∀ j < x.n, D' (x.gp.firstRow + i) j ↔
      D (x.gp.firstRow + i) j ∨ ∃ t < N * pc, row t = x.gp.firstRow + i ∧ lane t = j)
    (hsl : ∀ s ∈ sl, s + 64 ≤ 560)
    (hC : Copied d.dmem (winPiece x.gp row lane x.w pc) (bufPiece a pc) (8 * pc) (StkB x.F x.Sc sl) N d'.dmem)
    (hdf : d'.df = false) : x.RunG D' l len f d' := by
  obtain ⟨h1, h2⟩ := drained_bytes hpl hR hx.win_nw (hx.win_stkB hsl) hC
  refine hx.runG_step hrun hC.kept hC.same (fun p hp ↦ ?_) (fun i hi j hj ↦ ?_) hdf
  · rcases hp with ⟨q, hq, hp⟩ | hp
    · exact .inr (.inr (win_piece hpl hR hq hp))
    · exact .inl (hx.stkB hsl hp)
  · by_cases hc : ∃ t < N * pc, row t = x.gp.firstRow + i ∧ lane t = j
    · refine ⟨fun _ ↦ ?_, fun hn ↦ absurd ((hD i hi j hj).mpr (.inr hc)) hn⟩
      obtain ⟨t, ht, e1, e2⟩ := hc
      rw [← e1, ← e2]
      exact bytesAt_move (hLG t ht) (h1 t ht)
    · have hk := h2 (x.gp.firstRow + i) j (Nat.le_add_right _ _) (by omega) hj fun t ht e ↦ hc ⟨t, ht, e⟩
      exact ⟨fun hd ↦ bytesAt_move ((hrun.win i hi j hj).1 (((hD i hi j hj).mp hd).resolve_right hc)) hk,
        fun hd ↦ bytesAt_move ((hrun.win i hi j hj).2 fun h ↦ hd ((hD i hi j hj).mpr (.inl h))) hk⟩

/-- **After a gather**: the claim as before, the buffer the group's cells, none of them done. -/
theorem Ok.gathered (hrun : x.RunG D l len f d) (hpl : Placing x.gp (N * pc) row lane) (hR : Runs x.gp row lane pc N)
    (hb : Bf l d.dmem a (N * pc)) (hD : ∀ t < N * pc, ¬ D (row t) (lane t)) (hsl : ∀ s ∈ sl, s + 64 ≤ 560)
    (hC : Copied d.dmem (bufPiece a pc) (winPiece x.gp row lane x.w pc) (8 * pc) (StkB x.F x.Sc sl) N d'.dmem)
    (hdf : d'.df = false) : x.RunG D l len f d' ∧
      ∀ t < N * pc, BytesAt d'.dmem (Commit.off a (8 * t)) (x.f0 (row t) (lane t)).toBytes := by
  refine ⟨hx.runG_stack hrun hC.kept hC.same (fun p hp ↦ ?_) hdf, fun t ht ↦ ?_⟩
  · rcases hp with ⟨q, hq, hp⟩ | hp
    · exact .inr (hb.piece hq hp)
    · exact .inl (hx.stkB hsl hp)
  · have h1 := hpl.lo t ht; have h2 := hpl.hi t ht
    have hw := (hrun.win (row t - x.gp.firstRow) (by omega) (lane t) (hpl.lane_lt t ht)).2
    rw [show x.gp.firstRow + (row t - x.gp.firstRow) = row t by omega] at hw
    exact bytesAt_move (hw (hD t ht)) (gathered_bytes hR hC t ht)

/-- **A byte of the lines off a loop's copies** is kept by a drain. -/
theorem Ok.line_kept (hrun : RtIn x.scr d l len f) (hpl : Placing x.gp (N * pc) row lane)
    (hR : Runs x.gp row lane pc N) (hsl : ∀ s ∈ sl, s + 64 ≤ 560)
    (hC : Copied d.dmem (winPiece x.gp row lane x.w pc) (bufPiece a pc) (8 * pc) (StkB x.F x.Sc sl) N d'.dmem)
    {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : d'.dmem.get? p = d.dmem.get? p := by
  refine hC.same p fun hq ↦ ?_
  rcases hq with ⟨q, hq, hq'⟩ | hq
  · exact hx.line_win hrun hp (win_piece hpl hR hq hq')
  · exact hx.line_scratch hrun hp (hx.scratch_ret (hx.stkB hsl hq))

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
