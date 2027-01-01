module

public import ProverX64V3Clmul.Execute.PopFail.Facts
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Execute.PopFail.Cuts
import ProverX64V3Clmul.Execute.Pop
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Stream::pop`'s failing call meets its contract (x86-64)

`popFail_E`: `SegWalk.PopFailE` with `Sr + 304` bytes of stack, from the pinned code and `format_inner`'s
contract with `Sr`, under any run; `popFailHole_spec`: `SegWalk.PopFailHoleOk`. The entry tests the entries' pointer and the cursor (`entry_step`); each of the three failing paths
formats its message (`none_step`, `exh_step`, `len_step`) and moves it into the result. The path of a pop that succeeds
is excluded: the model's pop fails.
-/

namespace ProverX64V3Clmul.Execute.PopFail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.Fmt
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegRun (StreamAt)
open ProverX64V3Clmul.Execute.ErrNew (ofNat_toNat' lt8 wordAt_wr load_of)
open ProverX64V3Clmul.Execute.StreamPop
open ProverAsm.Model.Execute (Stream Fault)

/-! ## The templates -/

/-- ``"no witness stream `{}`"``. -/
def nonePieces : List FmtPiece :=
  [.lit [110, 111, 32, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96], .arg, .lit [96]]

/-- ``"witness stream `{}` exhausted (needs entry {}, has {})"``. -/
def exhPieces : List FmtPiece :=
  [.lit [119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96], .arg,
    .lit [96, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 32, 40, 110, 101, 101, 100, 115, 32, 101, 110, 116, 114,
      121, 32], .arg, .lit [44, 32, 104, 97, 115, 32], .arg, .lit [41]]

/-- ``"witness `{}` entry {} holds {} values, the destination {}"``. -/
def lenPieces : List FmtPiece :=
  [.lit [119, 105, 116, 110, 101, 115, 115, 32, 96], .arg, .lit [96, 32, 101, 110, 116, 114, 121, 32], .arg,
    .lit [32, 104, 111, 108, 100, 115, 32], .arg,
    .lit [32, 118, 97, 108, 117, 101, 115, 44, 32, 116, 104, 101, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111,
      110, 32], .arg]

theorem none_mem [Kraken.Labels] : (popMissingLabel, fmtTemplate nonePieces) ∈ popTemplates := by
  rw [show fmtTemplate nonePieces = [19, 110, 111, 32, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101,
      97, 109, 32, 96, 192, 1, 96, 0] by decide +kernel]
  simp [popTemplates, errConsts]

theorem exh_mem [Kraken.Labels] : (popExhaustedLabel, fmtTemplate exhPieces) ∈ popTemplates := by
  rw [show fmtTemplate exhPieces = [16, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32,
      96, 192, 25, 96, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 32, 40, 110, 101, 101, 100,
      115, 32, 101, 110, 116, 114, 121, 32, 192, 6, 44, 32, 104, 97, 115, 32, 192, 1, 41, 0] by decide +kernel]
  simp [popTemplates, errConsts]

theorem len_mem [Kraken.Labels] : (popLengthLabel, fmtTemplate lenPieces) ∈ popTemplates := by
  rw [show fmtTemplate lenPieces = [9, 119, 105, 116, 110, 101, 115, 115, 32, 96, 192, 8, 96, 32, 101, 110, 116,
      114, 121, 32, 192, 7, 32, 104, 111, 108, 100, 115, 32, 192, 25, 32, 118, 97, 108, 117, 101,
      115, 44, 32, 116, 104, 101, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32, 192,
      0] by decide +kernel]
  simp [popTemplates, errConsts]

/-! ## The calls' preconditions -/

section
variable [Host] {k : Nat} {E : RunCfg} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData} {A : Cut2} {Sy : SState}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- What a call reads: bytes of data memory that do not wrap, none of the runtime's, none on its stack, none of its
result's at the frame's `o`; the run may read them. -/
def Rd (E : RunCfg) (σ0 : RtState) (Sr : Nat) (m0 : MachineData) (o : Nat) (d : MachineData) (r : BitVec 64 × Nat) : Prop :=
  (Mapped d.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬σ0.own (r.1 + BitVec.ofNat 64 i) ∧
    ¬scratchRet d Sr (r.1 + BitVec.ofNat 64 i) ∧ ¬InRange (fr m0 o) 24 (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ i < r.2, RdLive E σ0 (r.1 + BitVec.ofNat 64 i)

/-- Read-only bytes. -/
theorem rd_ro (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel (Rl σ0 NoX)) m0.dmem d.dmem) {o : Nat} (ho : o + 24 ≤ 304)
    {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (h : ∀ i < n, RoByte E σ0 S m0 (a + BitVec.ofNat 64 i)) :
    Rd E σ0 Sr m0 o d (a, n) := by
  unfold Rd
  dsimp only
  refine ⟨⟨fun i hi ↦ kept_out (fun _ h ↦ h) hk (ro_not_out he.rt.1 (by omega) (h i hi)), hnw, fun i hi ↦ ⟨(h i hi).2.1, fun hs ↦ (h i hi).2.2.1
    (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack he.rt hS hd hs).1, fun hr ↦ (h i hi).2.2.1 ?_⟩⟩, fun i hi ↦ (h i hi).2.2.2⟩
  have hF : fsz ≤ S := by omega
  have hF' : 304 ≤ S := hF
  have hs := he.rt.1.1
  have hs1 := he.rt.1.2.1
  rw [fr_range he.rt.1 hF (by omega) (by decide)] at hr
  have hz : fsz = 304 := rfl
  rw [scratchRet_iff he.rt.1]
  omega

/-- Bytes of the frame past the return slot, off the result. -/
theorem rd_fr (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel (Rl σ0 NoX)) m0.dmem d.dmem) {o : Nat} (ho : o + 24 ≤ 304)
    {o' n : Nat} (h8 : 8 ≤ o') (hn : 0 < n) (h : o' + n ≤ 304) (hap : o' + n ≤ o ∨ o + 24 ≤ o') :
    Rd E σ0 Sr m0 o d (fr m0 o', n) := by
  have hF : fsz ≤ S := by omega
  have hF' : 304 ≤ S := hF
  have hs := he.rt.1
  have h0 := hs.1
  have h1 := hs.2.1
  have hb : ∀ i < n, (fr m0 o' + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 304 + o' + i := fun i hi ↦ by
    rw [fr_add, fr_toNat hs hF (by omega), Nat.add_assoc]
  have hscr : ∀ i < n, scratchRet m0 S (fr m0 o' + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [fr_add]
    exact fr_scr hs hF (by omega)
  refine ⟨⟨fun i hi ↦ by rw [fr_add]; exact kept_out (fun _ h ↦ h) hk (fr_not_out he.rt hF (by omega)), ?_, fun i hi ↦
    ⟨(ProverAsm.Bus.X64.LayoutTables.rtPre_stack_ok he.rt (hscr i hi)).2, fun hr ↦ ?_, fun hr ↦ ?_⟩⟩,
      fun i hi ↦ .inl fun d ↦ he.stkE _ (he.stk _ (hscr i hi)) d⟩
  · show (fr m0 o').toNat + n ≤ 2 ^ 64
    rw [fr_toNat hs hF (by omega)]
    omega
  · have := (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack he.rt hS hd hr).2
    have e := hb i hi
    rw [e] at this
    have : fsz = 304 := rfl
    omega
  · rw [fr_range hs hF (by omega) (by decide), hb i hi] at hr
    omega

/-- **`format_inner`'s precondition at a call**: the template a constant of the list, the argument array at the frame's
`32`, the result at the frame's `o`; the arguments and what they read given. -/
theorem fmt_pre (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S)
    (hA : AtP k m0 σ0 S A (NameP E rt S σ0 m0) g st) (h0 : A.rs[0]? = some (17, 312))
    (hb : A.born = []) (hd0 : A.dirty = [(0, 0, fsz)]) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hw : writesWithin Sy [(0, 0, fsz)] = true)
    (hl : limOk [] A [(0, 0, fsz)] = true) {o : Nat} (ho : 32 + 24 ≤ o + 24 ∧ o + 24 ≤ 304)
    (hrdi : reg st1.data .rdi = fr m0 o) (hrdx : reg st1.data .rdx = fr m0 32)
    {l : Label} {ps : List FmtPiece} (hrsi : reg st1.data .rsi = addrOf l) (hmem : (l, fmtTemplate ps) ∈ popTemplates)
    (hok : ∀ p ∈ ps, p.ok = true) (hlt : (fmtTemplate ps).length < 2 ^ 62) {args : List FmtArg} (hn : fmtArgCount ps = args.length)
    (hsz : 0 < args.length ∧ 32 + 16 * args.length ≤ o) {ts : List (List UInt8)}
    (hargs : FmtArgsAt st1.data.dmem (fr m0 32) args ts)
    (hrd : ∀ r ∈ args.flatMap FmtArg.reads, Rd E σ0 Sr m0 o st1.data r) :
    FmtAt E rt Sr σ0 ps args ts st1.data := by
  have hF : fsz ≤ S := by omega
  have hF' : 304 ≤ S := hF
  have hs := he.rt.1
  have hs0 := hs.1
  have hs1 := hs.2.1
  obtain ⟨hdf, hrt, -⟩ := hA.p
  have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
  have hd := rsp_leaf hA h0 hm hrsp
  have hrt1 := rtIn_leaf he.rt hF (fun _ h ↦ h) hA h0 hb (W := []) (fun _ h ↦ by cases h) hm hw hl hrt
  -- a read-only byte is the entry's
  have hag : ∀ p, RoByte E σ0 S m0 p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ by
    refine (hm.sameOutside_within hA.wf hw p fun h ↦ hp.2.2.1 (lim_scr hs hF hA h0 h)).trans (hA.frame p fun h ↦ ?_)
    rcases h with h | h | h | h
    · rw [hd0] at h
      exact hp.2.2.1 (lim_scr hs hF hA h0 h)
    · exact h
    · exact ro_not_out hs hF hp h
    · exact ro_not_out hs hF hp (.inr (.inr (.inr h)))
  have hct : ∀ {l' : Label} {bs : List UInt8}, (l', bs) ∈ popTemplates → BytesAt st1.data.dmem (addrOf l') bs :=
    fun h i hi ↦ by
      obtain ⟨h1, -, h3⟩ := he.const h
      rw [hag _ (h3 i hi)]
      exact h1 i hi
  have hrdc : ∀ {l' : Label} {bs : List UInt8}, (l', bs) ∈ popTemplates →
      Rd E σ0 Sr m0 o st1.data (addrOf l', bs.length) := fun h ↦ by
    obtain ⟨-, h2, h3⟩ := he.const h
    exact rd_ro he hS hd hk1 ho.2 h2 h3
  have key : ∀ r ∈ (addrOf l, (fmtTemplate ps).length) :: (fr m0 32, 16 * args.length) ::
      (args.flatMap FmtArg.reads ++ fmtConstRegions), Rd E σ0 Sr m0 o st1.data r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hrdc hmem
    rcases List.mem_cons.mp hr with rfl | hr
    · exact rd_fr he hS hd hk1 ho.2 (by decide) (by omega) (by omega) (.inl hsz.2)
    rcases List.mem_append.mp hr with hr | hr
    · exact hrd r hr
    · simp only [fmtConstRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := hrdc digits_pop
        rwa [fmtDigits_length] at this
      · have := hrdc vt_pop
        rwa [strWriteVtBytes_length] at this
  have hres := he.rt.2.2.2.2.2
  refine ⟨⟨rtPre_callee he.rt hS (Y := NoX) (fun _ h ↦ h.elim) hd hk1 hrt1, (by call_rule hm.df.trans hdf), ?_, hok, hlt, hn, ?_, ?_,
    .of_bytes (hct digits_pop) (hct vt_pop), ?_, ?_⟩, fun r hr q hq ↦ ?_⟩
  · rw [hrdx, fr_toNat hs hF (by decide)]
    have := he.align
    omega
  · rw [hrsi]
    exact hct hmem
  · rw [hrdx]
    exact hargs
  · rw [hrdi]
    have hscr : ∀ i < 24, scratchRet m0 S (fr m0 o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [fr_add]
      exact fr_scr hs hF (by omega)
    have hbt := fr_toNat hs hF (o := 0) (by decide)
    rw [show fr m0 0 = rspOf m0 - BitVec.ofNat 64 fsz from BitVec.add_zero _] at hbt
    refine ⟨fun i hi ↦ by rw [fr_add]; exact kept_out (fun _ h ↦ h) hk1 (fr_not_out he.rt hF (by omega)), ?_, fun p hp ↦ ?_,
      fun l' hl' i hi hp ↦ ?_, ?_⟩
    · show (fr m0 o).toNat + 24 ≤ 2 ^ 64
      rw [fr_toNat hs hF (by omega)]
      omega
    · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
      exact (ProverAsm.Bus.X64.LayoutTables.rtPre_stack_ok he.rt (hscr i hi)).2
    · obtain ⟨j, hj, he'⟩ := InRange.offset hp
      exact hres l' hl' i hi (he' ▸ hscr j hj)
    · right
      have e : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 304 - Sr := by
        rw [hd, ProverAsm.Bus.X64.LayoutTables.rsp_sub (by rw [hbt]; have : fsz = 304 := rfl; omega), hbt]
        omega
      rw [e, fr_toNat hs hF (by omega)]
      have : fsz = 304 := rfl
      omega
  · rw [hrsi, hrdx, hrdi]
    exact fun r hr ↦ (key r hr).1
  · unfold fmtRegs at hr
    rw [hrsi, hrdx] at hr
    obtain ⟨i, hi, rfl⟩ := InRange.offset hq
    exact (key r hr).2 i hi

/-- **The name's argument** (a `&str` at the frame's `96`): its text, whatever the bytes are, and what it reads. -/
theorem name_arg (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel (Rl σ0 NoX)) m0.dmem d.dmem) {o : Nat} (ho : 112 ≤ o ∧ o + 24 ≤ 304)
    {q n : BitVec 64} (hnw : NoWrap q n.toNat) (hro : ∀ j < n.toNat, RoByte E σ0 S m0 (q + BitVec.ofNat 64 j))
    (hq : WordAt d.dmem (fr m0 96) 8 q.toNat) (hn : WordAt d.dmem (fr m0 104) 8 n.toNat) :
    (∃ t, (FmtArg.str (fr m0 96).toNat q.toNat n.toNat).TextAt d.dmem t) ∧
      ∀ r ∈ (FmtArg.str (fr m0 96).toNat q.toNat n.toNat).reads, Rd E σ0 Sr m0 o d r := by
  have h1 := rd_ro he hS hd hk ho.2 hnw hro
  obtain ⟨t, htl, htb⟩ := exists_bytesAt h1.1.1
  refine ⟨⟨t, ?_⟩, fun r hr ↦ ?_⟩
  · show WordAt d.dmem (BitVec.ofNat 64 (fr m0 96).toNat) 8 q.toNat ∧
      WordAt d.dmem (BitVec.ofNat 64 (fr m0 96).toNat + 8#64) 8 n.toNat ∧ t.length = n.toNat ∧
        BytesAt d.dmem (BitVec.ofNat 64 q.toNat) t
    rw [ofNat_toNat', ofNat_toNat', show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, fr_add]
    exact ⟨hq, hn, htl, htb⟩
  · simp only [FmtArg.reads, List.mem_cons, List.not_mem_nil, or_false, ofNat_toNat'] at hr
    rcases hr with rfl | rfl
    · exact rd_fr he hS hd hk ho.2 (by decide) (by decide) (by decide) (.inl ho.1)
    · exact h1

end

/-! ## The cuts' regions are the run's -/

section
variable [Host] {k : Nat} {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The frame, the result and regions `rest`, which are read only. -/
theorem cut_in (hE : E.Ok) (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) (hA : AtP k m0 σ0 S A P g st) {rest : List (BitVec 64 × Nat)}
    (hreg : A.regions g = (g 17, 312) :: (g 5, 72) :: rest)
    (hr : ∀ r b n, rest[r]? = some (b, n) → r + 2 ∈ A.ro ∧ ∀ i < n, RdLive E σ0 (b + BitVec.ofNat 64 i))
    {d : DataMem} (hla : rest ≠ [] → rt.Inv σ0 d ∧ LiveApart σ0 d) : A.In (E.Rd d) (E.Wr d) g := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := hA.fixed.base_eq
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have key : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      E.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ A.ro → E.Wr d (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      cases hb
      rw [h17]
      exact (hE.stk d _ (he.stk _ (fr_scr he.rt.1 hF hi))).imp_right fun h _ ↦ h
    | 1, hb =>
      cases hb
      rw [h5]
      exact (he.outE d _ (inRange_add hi)).imp_right fun h _ ↦ h
    | r + 2, hb =>
      obtain ⟨h1, h2⟩ := hla (List.ne_nil_of_mem (List.mem_of_getElem? (l := rest) hb))
      exact ⟨((hr r b n hb).2 i hi).at hE (he.rtE ▸ h1) h2, fun h ↦ absurd (hr r b n hb).1 h⟩
  exact key

/-- A cut before `format_inner`: also the stream and regions `more`. -/
theorem body_in (hE : E.Ok) (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) (hA : AtP k m0 σ0 S A P g st) {more : List (BitVec 64 × Nat)}
    (hreg : A.regions g = (g 17, 312) :: (g 5, 72) :: (g 4, 40) :: more) (h2 : A.ro.contains 2 = true)
    (hr : ∀ r b n, more[r]? = some (b, n) → r + 3 ∈ A.ro ∧ ∀ i < n, RdLive E σ0 (b + BitVec.ofNat 64 i))
    {d : DataMem} (hla : rt.Inv σ0 d ∧ LiveApart σ0 d) :
    A.In (E.Rd d) (E.Wr d) g := by
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  refine cut_in hE he hF hA hreg (fun r b n hb ↦ ?_) fun _ ↦ hla
  match r, hb with
  | 0, hb =>
    cases hb
    exact ⟨by simpa using h2, fun i hi ↦ by rw [h4]; exact (he.stream i hi).2.2.2⟩
  | r + 1, hb => exact hr r b n hb

/-- A cut after it. -/
theorem post_in (hE : E.Ok) (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) (hA : AtP k m0 σ0 S A P g st)
    (hreg : A.regions g = [(g 17, 312), (g 5, 72)]) (d : DataMem) : A.In (E.Rd d) (E.Wr d) g :=
  cut_in hE he hF hA hreg (fun _ _ _ h ↦ by cases h) fun h ↦ absurd rfl h

end

/-! ## The paths -/

section
variable [Host] {k : Nat} {E : RunCfg} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- The name `n` and at most three numbers in a template of at most 200 bytes. -/
theorem len_ok {ps : List FmtPiece} {xs : List FmtArg} {p q n : Nat} (hp : (fmtTemplate ps).length ≤ 200) (hx : (xs.map FmtArg.maxLen).sum ≤ 200) (hn : n < 2 ^ 59) :
    (fmtTemplate ps).length + ((FmtArg.str p q n :: xs).map FmtArg.maxLen).sum ≤ 2 ^ 60 := by
  simp only [List.map_cons, List.sum_cons, show (FmtArg.str p q n).maxLen = n from rfl]
  exact Nat.le_trans (Nat.add_le_add hp (Nat.add_le_add (Nat.le_of_lt hn) hx)) (by decide)

/-- **No entries.** -/
theorem none_step (hp : Placed code k) (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) (hE : E.Ok) (hfmt : FormatInnerFn E rt Sr)
    (hA : AtP k m0 σ0 S noneC (NameP E rt S σ0 m0) g st) :
    Eventually E.tr (Done E rt S σ0 m0) st := by
  have hF : fsz ≤ S := by omega
  refine At2.walkE hE hp hA (body_in hE he hF hA rfl rfl (fun _ _ _ h ↦ by cases h) ⟨hA.p.2.1.1.1.1, hA.p.2.1.1.1.2.1⟩) (cuts := []) (jt := jumpTable code) wNone ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hr0 := reg0 hA (F := fsz) rfl
  have hp0 := fun o ↦ ptr0 hA (F := fsz) rfl o
  have hrdi : reg st1.data .rdi = fr m0 152 := (hm.regs .rdi (.ptr 0 152) rfl).trans (hp0 152)
  have hrdx : reg st1.data .rdx = fr m0 32 := (hm.regs .rdx (.ptr 0 32) rfl).trans (hp0 32)
  have hd := rsp_leaf hA rfl hm rfl
  have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, -, -, hnw, hro, hsn⟩ := hA.p
  have wd : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 312 →
      (∀ i < 8, findWrite 0 (o + i) (wNone.S0.mem ++ wNone.S0.known) = some (v, i)) →
      WordAt st1.data.dmem (fr m0 o) 8 (v.eval (noneC.envAt k g st.data)).toNat := fun ho hw ↦
    known_word hm hr0 ho hw
  have w96 := wd (o := 96) (v := .var 23) (by decide) (by decide +kernel)
  have w104 := wd (o := 104) (v := .var 24) (by decide) (by decide +kernel)
  have w32 := wd (o := 32) (v := .ptr 0 96) (by decide) (by decide +kernel)
  have w40 := wd (o := 40) (v := .label
    "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul") (by decide)
    (by decide +kernel)
  rw [show (Sym.ptr 0 96).eval (noneC.envAt k g st.data) = fr m0 96 from hp0 96] at w32
  obtain ⟨⟨t, ht⟩, hrd⟩ := name_arg he hS hd hk1 (o := 152) (by decide) hnw hro w96 w104
  have hpre : FmtAt E rt Sr σ0 nonePieces [.str (fr m0 96).toNat (g 23).toNat (g 24).toNat] [t] st1.data :=
    fmt_pre he hS hA rfl rfl rfl hm rfl (by decide +kernel) (by decide +kernel) (by decide) hrdi hrdx
      (hm.regs .rsi (.label popMissingLabel) rfl) none_mem (by decide +kernel) (by decide +kernel) rfl (by show 0 < 1 ∧ 48 ≤ 152; decide)
      ⟨w32, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, fr_add]; exact w40⟩, ht, trivial⟩
      (by rw [List.flatMap_singleton]; exact hrd)
  refine Eventually.bindR (fmt_call (B := postN) he hS hE hfmt hA rfl rfl rfl hm (o := 152) (by decide) hpc rfl rfl hrdi
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) hpre
    (hsn.imp_right (len_ok (by decide +kernel) (Nat.le_of_ble_eq_true rfl)))) fun st2 h ↦ ?_
  rcases h with ⟨g2, hB⟩ | h
  · refine At2.walkE hE hp hB (post_in hE he hF hB rfl _) (cuts := []) (jt := jumpTable code) wPostN ⟨trivial, trivial⟩
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ ?_, trivial⟩
    exact fault_done he hF (by decide) hB rfl rfl rfl rfl hm3 hpc3 (by decide +kernel) okN
  · exact .done _ (.inr h)

/-- **The cursor past the entries.** -/
theorem exh_step (hp : Placed code k) (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) (hE : E.Ok) (hfmt : FormatInnerFn E rt Sr)
    (hA : AtP k m0 σ0 S exhC (NameP E rt S σ0 m0) g st) :
    Eventually E.tr (Done E rt S σ0 m0) st := by
  have hF : fsz ≤ S := by omega
  refine At2.walkE hE hp hA (body_in hE he hF hA rfl rfl (fun _ _ _ h ↦ by cases h) ⟨hA.p.2.1.1.1.1, hA.p.2.1.1.1.2.1⟩) (cuts := []) (jt := jumpTable code) wExh ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hr0 := reg0 hA (F := fsz) rfl
  have hp0 := fun o ↦ ptr0 hA (F := fsz) rfl o
  have hrdi : reg st1.data .rdi = fr m0 224 := (hm.regs .rdi (.ptr 0 224) rfl).trans (hp0 224)
  have hrdx : reg st1.data .rdx = fr m0 32 := (hm.regs .rdx (.ptr 0 32) rfl).trans (hp0 32)
  have hd := rsp_leaf hA rfl hm rfl
  have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, -, -, hnw, hro, hsn⟩ := hA.p
  have wd : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 312 →
      (∀ i < 8, findWrite 0 (o + i) (wExh.S0.mem ++ wExh.S0.known) = some (v, i)) →
      WordAt st1.data.dmem (fr m0 o) 8 (v.eval (exhC.envAt k g st.data)).toNat := fun ho hw ↦
    known_word hm hr0 ho hw
  have w96 := wd (o := 96) (v := .var 23) (by decide) (by decide +kernel)
  have w104 := wd (o := 104) (v := .var 24) (by decide) (by decide +kernel)
  have w32 := wd (o := 32) (v := .ptr 0 96) (by decide) (by decide +kernel)
  have w40 := wd (o := 40) (v := .label
    "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul") (by decide)
    (by decide +kernel)
  have w48 := wd (o := 48) (v := .ptr 0 112) (by decide) (by decide +kernel)
  have w56 := wd (o := 56) (v := .label "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt")
    (by decide) (by decide +kernel)
  have w64 := wd (o := 64) (v := .ptr 0 16) (by decide) (by decide +kernel)
  have w72 := wd (o := 72) (v := .label "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt")
    (by decide) (by decide +kernel)
  rw [show (Sym.ptr 0 96).eval (exhC.envAt k g st.data) = fr m0 96 from hp0 96] at w32
  rw [show (Sym.ptr 0 112).eval (exhC.envAt k g st.data) = fr m0 112 from hp0 112] at w48
  rw [show (Sym.ptr 0 16).eval (exhC.envAt k g st.data) = fr m0 16 from hp0 16] at w64
  obtain ⟨⟨t, ht⟩, hrd⟩ := name_arg he hS hd hk1 (o := 224) (by decide) hnw hro w96 w104
  have r112 := rd_fr he hS hd hk1 (o := 224) (o' := 112) (n := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have r16 := rd_fr he hS hd hk1 (o := 224) (o' := 16) (n := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have hpre : FmtAt E rt Sr σ0 exhPieces [.str (fr m0 96).toNat (g 23).toNat (g 24).toNat,
      .usize (fr m0 112).toNat, .usize (fr m0 16).toNat] [t, _, _] st1.data :=
    fmt_pre he hS hA rfl rfl rfl hm rfl (by decide +kernel) (by decide +kernel) (by decide) hrdi hrdx
      (hm.regs .rsi (.label popExhaustedLabel) rfl) exh_mem (by decide +kernel) (by decide +kernel) rfl (by show 0 < 3 ∧ 80 ≤ 224; decide)
      ⟨w32, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [e8, fr_add]; exact w40⟩, ht,
        by rw [e16, fr_add]; exact w48, ⟨_, List.mem_cons_self, by rw [e16, e8, fr_add, fr_add]; exact w56⟩,
        ⟨_, ⟨by rw [ofNat_toNat']; exact r112.1.1, rfl⟩, rfl⟩,
        by rw [e16, fr_add, fr_add]; exact w64,
        ⟨_, List.mem_cons_self, by rw [e16, e8, fr_add, fr_add, fr_add]; exact w72⟩,
        ⟨_, ⟨by rw [ofNat_toNat']; exact r16.1.1, rfl⟩, rfl⟩, trivial⟩
      (fun r hr ↦ by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hr
        rcases hr with hr | hr | hr
        · exact hrd r hr
        · rw [show (FmtArg.usize (fr m0 112).toNat).reads = [(BitVec.ofNat 64 (fr m0 112).toNat, 8)] from rfl,
            List.mem_singleton, ofNat_toNat'] at hr
          exact hr ▸ r112
        · rw [show (FmtArg.usize (fr m0 16).toNat).reads = [(BitVec.ofNat 64 (fr m0 16).toNat, 8)] from rfl,
            List.mem_singleton, ofNat_toNat'] at hr
          exact hr ▸ r16)
  refine Eventually.bindR (fmt_call (B := postE) he hS hE hfmt hA rfl rfl rfl hm (o := 224) (by decide) hpc rfl rfl hrdi
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) hpre
    (hsn.imp_right (len_ok (by decide +kernel) (Nat.le_of_ble_eq_true rfl)))) fun st2 h ↦ ?_
  rcases h with ⟨g2, hB⟩ | h
  · refine At2.walkE hE hp hB (post_in hE he hF hB rfl _) (cuts := []) (jt := jumpTable code) wPostE ⟨trivial, trivial⟩
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ ?_, trivial⟩
    exact fault_done he hF (by decide) hB rfl rfl rfl rfl hm3 hpc3 (by decide +kernel) okE
  · exact .done _ (.inr h)

/-- **An entry at the cursor of another length.** -/
theorem len_step (hp : Placed code k) (he : Entry E rt S σ0 m0) (hS : Sr + fsz ≤ S) (hE : E.Ok) (hfmt : FormatInnerFn E rt Sr)
    (hA : AtP k m0 σ0 S lenC (NameP E rt S σ0 m0) g st)
    (hne : (lenC.envAt k g st.data).load 3 16 8 ≠ lenS.eval (lenC.envAt k g st.data))
    (hvE : ∀ i < 24, RdLive E σ0 (g 20 + BitVec.ofNat 64 i)) :
    Eventually E.tr (Done E rt S σ0 m0) st := by
  have hF : fsz ≤ S := by omega
  refine At2.walkE hE hp hA (body_in hE he hF hA (more := [(g 20, 24)]) rfl rfl (fun r b n h ↦ by
    match r, h with
    | 0, h => cases h; exact ⟨by decide, hvE⟩
    | r + 1, h => cases h) ⟨hA.p.2.1.1.1.1, hA.p.2.1.1.1.2.1⟩) (cuts := []) (jt := jumpTable code) wLen ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hr0 := reg0 hA (F := fsz) rfl
    have hp0 := fun o ↦ ptr0 hA (F := fsz) rfl o
    have hrdi : reg st1.data .rdi = fr m0 120 := (hm.regs .rdi (.ptr 0 120) rfl).trans (hp0 120)
    have hrdx : reg st1.data .rdx = fr m0 32 := (hm.regs .rdx (.ptr 0 32) rfl).trans (hp0 32)
    have hd := rsp_leaf hA rfl hm rfl
    have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨-, -, -, hnw, hro, hsn⟩ := hA.p
    have hp2 : (Sym.ptr 2 32).eval (lenC.envAt k g st.data) = reg m0 .rsi + BitVec.ofNat 64 32 := by
      show (lenC.envAt k g st.data).base 2 + BitVec.ofInt 64 ((32 : Nat) : Int) = _
      rw [show (lenC.envAt k g st.data).base 2 = g 4 from rfl, show g 4 = reg m0 .rsi from hA.fixed.regs .rsi,
        BitVec.ofInt_natCast]
    have wd : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 312 →
        (∀ i < 8, findWrite 0 (o + i) (wLen.S0.mem ++ wLen.S0.known) = some (v, i)) →
        WordAt st1.data.dmem (fr m0 o) 8 (v.eval (lenC.envAt k g st.data)).toNat := fun ho hw ↦
      known_word hm hr0 ho hw
    have w96 := wd (o := 96) (v := .var 23) (by decide) (by decide +kernel)
    have w104 := wd (o := 104) (v := .var 24) (by decide) (by decide +kernel)
    have w32 := wd (o := 32) (v := .ptr 0 96) (by decide) (by decide +kernel)
    have w40 := wd (o := 40) (v := .label
      "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul") (by decide)
      (by decide +kernel)
    have w48 := wd (o := 48) (v := .ptr 2 32) (by decide) (by decide +kernel)
    have w56 := wd (o := 56) (v := .label "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt")
      (by decide) (by decide +kernel)
    have w64 := wd (o := 64) (v := .ptr 0 16) (by decide) (by decide +kernel)
    have w72 := wd (o := 72) (v := .label "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt")
      (by decide) (by decide +kernel)
    have w80 := wd (o := 80) (v := .ptr 0 28) (by decide) (by decide +kernel)
    have w88 := wd (o := 88) (v := .label "_RNvXs8_NtNtNtCskADBYZwJmSU_4core3fmt3num3impmNtB9_7Display3fmt")
      (by decide) (by decide +kernel)
    rw [show (Sym.ptr 0 96).eval (lenC.envAt k g st.data) = fr m0 96 from hp0 96] at w32
    rw [hp2] at w48
    rw [show (Sym.ptr 0 16).eval (lenC.envAt k g st.data) = fr m0 16 from hp0 16] at w64
    rw [show (Sym.ptr 0 28).eval (lenC.envAt k g st.data) = fr m0 28 from hp0 28] at w80
    obtain ⟨⟨t, ht⟩, hrd⟩ := name_arg he hS hd hk1 (o := 120) (by decide) hnw hro w96 w104
    have rN := rd_ro he hS hd hk1 (o := 120) (by decide) (a := reg m0 .rsi + BitVec.ofNat 64 32) (n := 8)
      (by
        have h1 := he.noWrap
        show (reg m0 .rsi + BitVec.ofNat 64 32).toNat + 8 ≤ 2 ^ 64
        change (reg m0 .rsi).toNat + 40 ≤ 2 ^ 64 at h1
        rw [toNat_add_ofNat _ _ (by omega)]
        omega)
      fun i hi ↦ by rw [addr_add]; exact he.stream _ (by show 32 + i < 40; omega)
    have r16 := rd_fr he hS hd hk1 (o := 120) (o' := 16) (n := 8) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r28 := rd_fr he hS hd hk1 (o := 120) (o' := 28) (n := 4) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
    have hpre : FmtAt E rt Sr σ0 lenPieces [.str (fr m0 96).toNat (g 23).toNat (g 24).toNat,
        .usize (reg m0 .rsi + BitVec.ofNat 64 32).toNat, .usize (fr m0 16).toNat, .u32 (fr m0 28).toNat]
        [t, _, _, _] st1.data :=
      fmt_pre he hS hA rfl rfl rfl hm rfl (by decide +kernel) (by decide +kernel) (by decide) hrdi hrdx
        (hm.regs .rsi (.label popLengthLabel) rfl) len_mem (by decide +kernel) (by decide +kernel) rfl (by show 0 < 4 ∧ 96 ≤ 120; decide)
        ⟨w32, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [e8, fr_add]; exact w40⟩, ht,
          by rw [e16, fr_add]; exact w48, ⟨_, List.mem_cons_self, by rw [e16, e8, fr_add, fr_add]; exact w56⟩,
          ⟨_, ⟨by rw [ofNat_toNat']; exact rN.1.1, rfl⟩, rfl⟩,
          by rw [e16, fr_add, fr_add]; exact w64,
          ⟨_, List.mem_cons_self, by rw [e16, e8, fr_add, fr_add, fr_add]; exact w72⟩,
          ⟨_, ⟨by rw [ofNat_toNat']; exact r16.1.1, rfl⟩, rfl⟩,
          by rw [e16, fr_add, fr_add, fr_add]; exact w80,
          ⟨_, List.mem_cons_self, by rw [e16, e8, fr_add, fr_add, fr_add, fr_add]; exact w88⟩,
          ⟨_, ⟨by rw [ofNat_toNat']; exact r28.1.1, rfl⟩, rfl⟩, trivial⟩
        (fun r hr ↦ by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hr
          rcases hr with hr | hr | hr | hr
          · exact hrd r hr
          · rw [show (FmtArg.usize (reg m0 .rsi + BitVec.ofNat 64 32).toNat).reads =
                [(BitVec.ofNat 64 (reg m0 .rsi + BitVec.ofNat 64 32).toNat, 8)] from rfl,
              List.mem_singleton, ofNat_toNat'] at hr
            exact hr ▸ rN
          · rw [show (FmtArg.usize (fr m0 16).toNat).reads = [(BitVec.ofNat 64 (fr m0 16).toNat, 8)] from rfl,
              List.mem_singleton, ofNat_toNat'] at hr
            exact hr ▸ r16
          · rw [show (FmtArg.u32 (fr m0 28).toNat).reads = [(BitVec.ofNat 64 (fr m0 28).toNat, 4)] from rfl,
              List.mem_singleton, ofNat_toNat'] at hr
            exact hr ▸ r28)
    refine Eventually.bindR (fmt_call (B := postL) he hS hE hfmt hA rfl rfl rfl hm (o := 120) (by decide) hpc rfl rfl hrdi
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) hpre
      (hsn.imp_right (len_ok (by decide +kernel) (Nat.le_of_ble_eq_true rfl)))) fun st2 h ↦ ?_
    rcases h with ⟨g2, hB⟩ | h
    · refine At2.walkE hE hp hB (post_in hE he hF hB rfl _) (cuts := [113]) (jt := jumpTable code) wPostL ⟨trivial, trivial⟩
        ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
      have hC := next1 (B := copyL) hB hm3 hpc3 (σs := []) (lim := [(0, 0, fsz)]) (by decide +kernel) rfl rfl
        (by decide +kernel) (P' := StrP rt S σ0 m0 36)
        (StrP.leaf he hF hB rfl rfl hm3 (by decide +kernel) (by decide +kernel) okMove _)
      refine At2.walkE hE hp hC (post_in hE he hF hC rfl _) (cuts := []) (jt := jumpTable code) wCopyL ⟨trivial, trivial⟩
        ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ .done _ ?_, trivial⟩
      exact fault_done he hF (by decide) hC rfl rfl rfl rfl hm4 hpc4 (by decide +kernel) okL
    · exact .done _ (.inr h)
  · exfalso
    refine hne ?_
    have h : ((lenC.envAt k g st.data).load 3 16 8 == lenS.eval (lenC.envAt k g st.data)) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false', CmpOp.apply, low_W64] at this
      exact this
    exact beq_iff_eq.mp h

end

/-! ## The entry -/

section
variable [Host] {k : Nat} {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

theorem entry_at (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) :
    AtP k m0 σ0 S entry (fun _ d ↦ d = m0) (entryG m0 fsz []) ⟨m0, Host.addrOf k⟩ := by
  refine entry1 (rest := [(Reg64.rdi.idx, 72), (Reg64.rsi.idx, 40)]) (labs := []) (lw := []) (ret := 0) (ro := [2])
    (rs0 := [(reg m0 .rdi, 72), (reg m0 .rsi, 40)]) he.rt hF (fun _ h ↦ h.elim) (entry_regs (by decide)) ?_ ?_
    (fun _ h ↦ by cases h) rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact he.own_out hF
    · exact he.own_stream hF
  · intro r r' x x' hro hne h h'
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    have hlt' := (List.getElem?_eq_some_iff.mp h').1
    simp only [List.length_cons, List.length_nil] at hlt hlt'
    obtain rfl : r = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    obtain rfl : r' = 1 := by omega
    obtain rfl : (reg m0 .rdi, 72) = x := Option.some.inj h
    obtain rfl : (reg m0 .rsi, 40) = x' := Option.some.inj h'
    exact he.apart

/-- A cut's environment at the entry. -/
abbrev E0 (k : Nat) (m0 : MachineData) : Env := entry.envAt k (entryG m0 fsz []) m0

theorem e0_base : (E0 k m0).base 2 = reg m0 .rsi :=
  base_of (r := 1) (entry_regs (labs := []) (lw := []) (ret := 0) (ro := [2])
    (rest := [(Reg64.rdi.idx, 72), (Reg64.rsi.idx, 40)]) (by decide)) (x := (reg m0 .rsi, 40)) rfl

/-- A word of the stream, as the walk reads it. -/
theorem e0_load {o v : Nat} (ho : o + 8 ≤ 40) (h : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8 v) :
    (E0 k m0).load 2 o 8 = BitVec.ofNat 64 v := load_of (n := 40) e0_base (fun _ _ ↦ rfl) ho h

/-- What every cut past the entry knows. -/
theorem name_leaf (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) {Sy : SState} {st1 : MachineState} {g' : Nat → BitVec 64}
    (hm : Match (E0 k m0) Sy st1.data) (hw : writesWithin Sy [(0, 0, fsz)] = true)
    (e1 : g' 23 = (E0 k m0).load 2 0 8) (e2 : g' 24 = (E0 k m0).load 2 8 8) : NameP E rt S σ0 m0 g' st1.data := by
  have hA := entry_at (k := k) he hF
  obtain ⟨q, sl, hq, hsl, hsl63, hqnw, hqro⟩ := he.name
  have l0 : (E0 k m0).load 2 0 8 = BitVec.ofNat 64 q := e0_load (by decide) (by rw [BitVec.add_zero]; exact hq)
  have l8 : (E0 k m0).load 2 8 8 = BitVec.ofNat 64 sl := e0_load (by decide) hsl
  have hsl64 : (BitVec.ofNat 64 sl).toNat = sl := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hl : limOk [] entry [(0, 0, fsz)] = true := by decide +kernel
  refine ⟨hm.df.trans he.df, rtIn_leaf he.rt hF (fun _ h ↦ h) hA rfl rfl (W := []) (fun _ h ↦ by cases h) hm hw
    hl ⟨⟨⟨he.rt.2.1, he.rt.2.2.1, he.rt.2.2.2.2.1⟩, rfl, rfl⟩, fun _ h ↦ .inl h⟩,
    HoleKept.of_sameOutside (hm.sameOutside_within hA.wf hw) fun p h ↦ mapped_of_not_out
      (lim_ok he.rt hF hA rfl rfl (W := []) (fun _ h ↦ by cases h) hl h).1, ?_, ?_, he.short.imp_right fun h ↦ by rw [e2, l8, hsl64]; exact h sl hsl⟩
  · rw [e1, e2, l0, l8, hsl64]
    exact hqnw
  · rw [e1, e2, l0, l8, hsl64]
    exact hqro

/-- The entry's `Vec`, 24 bytes at the pointer the walk computes, is a fresh region of the length's cut. -/
theorem vec_fresh (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {g : Nat → BitVec 64} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz) (h5 : g 5 = reg m0 .rdi)
    (hown : Own σ0 S fsz NoX m0 (g 20, 24)) (hap : Apart (reg m0 .rdi) 72 (g 20) 24) :
    Fresh2 m0 d (OutP σ0 S m0) lenC g 3 := by
  have hreg : ∀ r x, (lenC.regions g)[r]? = some x →
      (r = 0 ∧ x = (g 17, 312)) ∨ (r = 1 ∧ x = (g 5, 72)) ∨ (r = 2 ∧ x = (g 4, 40)) ∨ (r = 3 ∧ x = (g 20, 24)) := by
    intro r x hx
    rw [show lenC.regions g = [(g 17, 312), (g 5, 72), (g 4, 40), (g 20, 24)] from rfl] at hx
    rcases r with _ | _ | _ | _ | r
    · exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
    · exact .inr (.inl ⟨rfl, (Option.some.inj hx).symm⟩)
    · exact .inr (.inr (.inl ⟨rfl, (Option.some.inj hx).symm⟩))
    · exact .inr (.inr (.inr ⟨rfl, (Option.some.inj hx).symm⟩))
    · cases hx
  intro r hr b n hx
  rcases hreg r _ hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨rfl, hx'⟩
  · omega
  · omega
  · omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
  refine ⟨fun i hi ↦ hk _ (mapped_of_not_out (hown.2.2 i hi).1), hown.2.1, fun r2 b2 n2 hne' hx2 hor ↦ ?_,
    fun _ i hi ↦ (hown.2.2 i hi).1, fun h ↦ by cases h⟩
  rcases hreg r2 _ hx2 with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [h17]
    exact frame_apart he.rt.1 hF hown.1 fun i hi ↦ (hown.2.2 i hi).2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [h5]
    exact Or.symm hap
  · exact absurd hor (by decide)
  · exact absurd rfl hne'

/-- An edge with fresh regions and no bounds (`Fmt.next1`'s, whose cut has no new region). -/
theorem next_fresh {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState} (hA : AtP k m0 σ0 S A P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat} (hok : edgeOk2 σs A B p Sy lim = true)
    (hfr : Fresh2 m0 st1.data (OutP σ0 S m0) B (gOf σs (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hcov : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hP : P' (gOf σs (A.envAt k g st.data)) st1.data) :
    AtP k m0 σ0 S B P' (gOf σs (A.envAt k g st.data)) st1 :=
  hA.next hm hpc hok hfr hal (by rw [hbd]; exact fun _ h ↦ by cases h)
    (fun _ h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim))) hP

/-- **An entry at the cursor**: the cut that compares the lengths. -/
theorem len_next (he : Entry E rt S σ0 m0) (hF : fsz ≤ S) {Sy : SState} {st1 : MachineState}
    (hm : Match (E0 k m0) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + 15))
    (hw : writesWithin Sy [(0, 0, fsz)] = true) (hok : edgeOk2 lenσ entry lenC 3 Sy [(0, 0, fsz)] = true)
    (hown : Own σ0 S fsz NoX m0 (gOf lenσ (E0 k m0) 20, 24))
    (hap : Apart (reg m0 .rdi) 72 (gOf lenσ (E0 k m0) 20) 24) :
    AtP k m0 σ0 S lenC (NameP E rt S σ0 m0) (gOf lenσ (E0 k m0)) st1 := by
  have hA := entry_at (k := k) he hF
  have hcov : (entry.dirty ++ [(0, 0, fsz)]).all (covered lenσ [] entry lenC) = true := by decide +kernel
  refine next_fresh (B := lenC) hA hm hpc hok
    (vec_fresh he hF (hm.kept_ro hA.wf) hA.fixed.base_eq (hA.fixed.regs .rdi) hown hap) ?_ rfl hcov
    (name_leaf he hF hm hw rfl rfl)
  · intro x hx
    rw [show lenC.aliases = [(entryS (.var 21) (.var 22), 3, 0)] from rfl, List.mem_singleton] at hx
    subst hx
    show _ = gOf lenσ (E0 k m0) 20 + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

/-- The entry's `Vec` is `24 · next` bytes into the entries. -/
theorem vec_addr {p : BitVec 64} {n : Nat} (h16 : (E0 k m0).load 2 16 8 = p)
    (h32 : (E0 k m0).load 2 32 8 = BitVec.ofNat 64 n) :
    gOf lenσ (E0 k m0) 20 = p + BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 ((E0 k m0).load 2 16 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
    ((E0 k m0).load 2 32 8) (BinOp.apply .mul .W64 ((E0 k m0).load 2 32 8) (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 8)) = _
  rw [h16, h32, Pop.entry_off, ProverX64V3Clmul.Execute.Word.add64_eval]

/-- The lengths differ: the code's comparison. -/
theorem len_ne {g : Nat → BitVec 64} {d : MachineData} {a : BitVec 64} {v len : Nat} (h20 : g 20 = a)
    (h3 : g 3 = reg m0 .rdx) (hv : WordAt d.dmem (a + BitVec.ofNat 64 16) 8 v) (hlen : u32Arg m0 .rdx = len)
    (hne : v ≠ len) : (lenC.envAt k g d).load 3 16 8 ≠ lenS.eval (lenC.envAt k g d) := by
  intro h
  refine hne ?_
  have hb : (lenC.envAt k g d).base 3 = a := h20
  rw [show (lenC.envAt k g d).load 3 16 8 = BitVec.ofNat 64 v from
      ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [hb]; exact hv),
    show lenS.eval (lenC.envAt k g d) = UnOp.apply .trunc .W32 (g 3) from rfl, h3] at h
  have h4 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 from LoopEnv.lt_of_wordAt hv)] at h4
  rw [h4, ← hlen]
  simp only [UnOp.apply, ext, low, Width.bits, u32Arg, BitVec.toNat_setWidth]
  omega

omit [Host] in
/-- The model's failing pop: an entry at the cursor of another length. -/
theorem pop_ne {stm : Stream} {len : Nat} {f : Fault} (h : stm.pop len = .error f) :
    ∀ ents, stm.entries = some ents → ∀ hn : stm.next < ents.size, ents[stm.next].length ≠ len := by
  intro ents he hn hl
  unfold Stream.pop at h
  rw [he] at h
  simp only [Array.getElem?_eq_getElem hn, hl, ne_eq, not_true_eq_false, ↓reduceIte] at h
  cases h

/-- The walk's two conditions on the way to the lengths. -/
theorem entry_conds {n len : Nat} {p : BitVec 64} (h16 : (E0 k m0).load 2 16 8 = p)
    (h24 : (E0 k m0).load 2 24 8 = BitVec.ofNat 64 len) (h32 : (E0 k m0).load 2 32 8 = BitVec.ofNat 64 n)
    (hl : len < 2 ^ 64) (hn : n < 2 ^ 64)
    (hc1 : (SBool.not (.cmp .ult .W64 (.load 2 32 8) (.load 2 24 8))).eval (E0 k m0) = false)
    (hc2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval (E0 k m0) = false) :
    n < len ∧ p ≠ 0 := by
  constructor
  · simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at hc1
    rw [h32, h24, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hn] at hc1
    exact hc1
  · simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne, ne_eq] at hc2
    rw [h16] at hc2
    exact hc2

/-- **The function from its entry**, on the facts of the contract. -/
theorem entry_step (hp : Placed code k) {Sr : Nat} (hE : E.Ok) (hfmt : FormatInnerFn E rt Sr) (hS : Sr + fsz ≤ S)
    (he : Entry E rt S σ0 m0) {n len v : Nat} {p : BitVec 64}
    (hp16 : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 16) 8 p.toNat)
    (hp24 : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 24) 8 len)
    (hp32 : WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 32) 8 n)
    (hvec : n < len → p ≠ 0 → WordAt m0.dmem (p + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 16) 8 v ∧
      NoWrap (p + BitVec.ofNat 64 (24 * n)) 24 ∧ Apart (reg m0 .rdi) 72 (p + BitVec.ofNat 64 (24 * n)) 24 ∧
      (∀ i < 24, RoByte E σ0 S m0 (p + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 i)) ∧ v ≠ u32Arg m0 .rdx) :
    Eventually E.tr (Done E rt S σ0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hF : fsz ≤ S := by omega
  have hA := entry_at (k := k) he hF
  have l16 : (E0 k m0).load 2 16 8 = p := by rw [e0_load (by decide) hp16, ofNat_toNat']
  have l24 : (E0 k m0).load 2 24 8 = BitVec.ofNat 64 len := e0_load (by decide) hp24
  have l32 : (E0 k m0).load 2 32 8 = BitVec.ofNat 64 n := e0_load (by decide) hp32
  refine At2.walkE hE hp hA (body_in hE he hF hA (more := []) rfl rfl (fun _ _ _ h ↦ by cases h) ⟨he.rt.2.1, he.rt.2.2.1⟩) (cuts := [15, 32, 55]) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact none_step hp he hS hE hfmt (next1 (B := noneC) hA hm hpc (σs := nameσ) (lim := [(0, 0, fsz)])
      (by decide +kernel) rfl rfl (by decide +kernel) (name_leaf he hF hm (by decide +kernel) rfl rfl))
  · exact exh_step hp he hS hE hfmt (next1 (B := exhC) hA hm hpc (σs := exhσ) (lim := [(0, 0, fsz)])
      (by decide +kernel) rfl rfl (by decide +kernel) (name_leaf he hF hm (by decide +kernel) rfl rfl))
  · obtain ⟨hc1, hc2, -⟩ := hc
    obtain ⟨hlt, hnz⟩ := entry_conds l16 l24 l32 (LoopEnv.lt_of_wordAt hp24) (LoopEnv.lt_of_wordAt hp32) hc1 hc2
    obtain ⟨hv, hnw, hap, hro, hne⟩ := hvec hlt hnz
    have hea := vec_addr l16 l32
    have hw : ∀ i < 8, st1.data.dmem.get? (p + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
        m0.dmem.get? (p + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hr := hro (16 + i) (by omega)
      rw [← addr_add] at hr
      exact hm.sameOutside_within hA.wf (lim := [(0, 0, fsz)]) (by decide +kernel) _
        fun h ↦ hr.2.2.1 (lim_scr he.rt.1 hF hA rfl h)
    exact len_step hp he hS hE hfmt (len_next he hF hm hpc (by decide +kernel) (by decide +kernel)
      (by rw [hea]; exact ⟨Nat.succ_pos 23, hnw, fun i hi ↦ ⟨ro_not_out he.rt.1 hF (hro i hi), (hro i hi).2.2.1⟩⟩)
      (by rw [hea]; exact hap)) (len_ne hea (hA.fixed.regs .rdx) (hv.of_agree hw) rfl hne) (by rw [hea]; exact fun i hi ↦ (hro i hi).2.2.2)

/-- **`Stream::pop`'s failing call meets its contract**, given `format_inner`'s with 304 bytes less of stack. -/
public theorem popFail_E (hp : Placed code k) {Sr : Nat} (hE : E.Ok) (hfmt : FormatInnerFn E E.rt Sr) :
    PopFailE E E.rt (Sr + 304) := by
  intro σ0 stm e len rd f hpop m0 ⟨⟨hpre, hin⟩, hsh⟩
  obtain ⟨hrt, hdf, hal, hout, hstm, hlen, hself, hent, hname, htmpl, hsnw, hrd⟩ := hpre
  have hf5 := faultTag_pop hpop
  have hmne := pop_ne hpop
  have hro : ∀ p, rd p → RoByte E σ0 (Sr + 304) m0 p := fun p hp ↦ ⟨(hrd p hp).1, (hrd p hp).2.1, (hrd p hp).2.2.1, hin.rd p hp⟩
  have apartOf : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, rd (a + BitVec.ofNat 64 i)) →
      Apart (reg m0 .rdi) 72 a n := fun {a n} hn h ↦
    ProverAsm.Bus.X64.LayoutTables.apart_of_pt (by decide) hn fun i hi j hj he ↦
      (hrd _ (h j hj)).2.2.2 (he ▸ inRange_add hi)
  have he : Entry E E.rt (Sr + 304) σ0 m0 := ⟨rfl, hrt, hdf, hal, hout, fun i hi ↦ hro _ (hself i hi), hsnw,
    apartOf (by decide) hself, by
      obtain ⟨q, sl, h1, h2, h3, h4, h5⟩ := hname
      exact ⟨q, sl, h1, h2, h3, h4, fun j hj ↦ hro _ (h5 j hj)⟩, hsh, htmpl, hin.stk, hin.out, hin.consts, hin.thaw, fun q h d ↦ (hE.stk d q h).1⟩
  rw [show Kraken.label! popLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.monoR (entry_step (n := stm.next) (len := e.2) (p := e.1)
    (v := match stm.entries with | some ents => (ents[stm.next]?.map List.length).getD 0 | none => 0)
    hp hE hfmt (Nat.le_refl _) he hstm.entries hstm.len hstm.next fun hlt hnz ↦ ?_) fun _ h ↦
      h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3 f hf5⟩) id
  obtain ⟨ents, hents⟩ : ∃ ents, stm.entries = some ents := by
    have := hstm.present
    rw [show (e.1 != 0) = true from bne_iff_ne.mpr hnz] at this
    exact Option.isSome_iff_exists.mp this
  have hn : stm.next < ents.size := by rw [hstm.size _ hents]; exact hlt
  obtain ⟨vh, ⟨-, -, hvl, -⟩, hvnw, hvro, -, -⟩ := hent ents hents hn
  rw [hents]
  simp only [Array.getElem?_eq_getElem hn, Option.map_some, Option.getD_some]
  exact ⟨hvl, hvnw, apartOf (by decide) hvro, fun i hi ↦ hro _ (hvro i hi), by rw [hlen]; exact hmne ents hents hn⟩

/-- **In the program's own run**, given `format_inner`'s contract. -/
public theorem popFailHole_spec (hp : Placed code k) {Sr : Nat} (hC : (seqCfg rt).Ok) (hfmt : FormatInnerSpec rt Sr) :
    PopFailHoleOk rt (Sr + 304) := fun σ stm e len rd f hpop m hm ↦
  Eventually.mono (popFail_E (E := seqCfg rt) hp hC (fun σ ps xs ts m h ↦ hfmt σ ps xs ts m h.1.1) σ stm e len rd f hpop m
    ⟨⟨hm, fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ .inl fun _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h⟩, .inl fun _ h ↦ h⟩) fun _ h ↦ h

end

#guard_axioms popFail_E
#guard_axioms popFailHole_spec

end ProverX64V3Clmul.Execute.PopFail
