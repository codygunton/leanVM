module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# A bit or limb hint's error paths (x86-64)

A bit or limb handler's piece (`PutKit.PCtx`), on a fault of its cell or its bits' base, calls the
shared `ExecError::new` and leaves through an error exit. Generic in the cuts:

- `word_low`: the low half of a word in memory;
- `reg0_frame`, `wp_W`: a byte of a cut's frame region is a frame byte; the piece's writes are the
  handler's;
- `hint_same`, `hint_load`: the hint's bytes at a cut are the entry's, its fields the loads;
- `err_leafG`: a call of `ExecError::new` from a cut whose machine has stepped to `s1`
  (`SegWalk.err_call`); at the cut after it `PErr` with `QE` (the frame's and the segment's
  ghosts);
- `err_exitG`: from there an edge that writes nothing to an error exit: `ErrOut`.

`Err.lean` states their common case (a literal tag, no frame bounds).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH frameBytes frame_byte frame_sub
  toNat_ofNat_lt sub8_add word_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall apart_sub)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- After `ExecError::new`: the frame's and the segment's ghosts. -/
def QE (c : HCtx) (g : Nat → BitVec 64) : Prop := g 17 = c.R - 8#64 ∧ g 20 = c.sa

end

public section

/-! ## The model -/

/-! ## Words -/

/-- **The low half of a word** whose first four bytes hold `x`. -/
theorem word_low {d : DataMem} {a : BitVec 64} {x : Nat}
    (h8 : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome) (h : WordAt d a 4 x) :
    (word d a).toNat % 2 ^ 32 = x := by
  have h8' : WordAt d a 8 (wordOf d a 8) := ⟨h8, rfl⟩
  have hlt := FrameAddress.wordAt_lt h8'
  rw [word_of_wordAt h8', toNat_ofNat_lt (lt_of_lt_of_le hlt (by decide)), ← h.2]
  show wordOf d a (4 + 1 + 1 + 1 + 1) % 2 ^ 32 = wordOf d a 4
  have e : ∀ n, wordOf d a (n + 1) =
      wordOf d a n + ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := fun n ↦ by
    simp only [wordOf, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
  have h4 := FrameAddress.wordAt_lt (⟨fun i hi ↦ h8 i (by omega), rfl⟩ : WordAt d a 4 (wordOf d a 4))
  rw [e (4 + 1 + 1 + 1), e (4 + 1 + 1), e (4 + 1), e 4]
  simp only [Nat.reduceAdd, Nat.reducePow] at h4 ⊢
  omega

/-! ## Frame bytes -/

variable [Host] {c : HCtx}

/-- **A byte of the frame's region** (region 0, from `R - 8`) is a frame byte. -/
theorem reg0_frame (H : HFrame c) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 2808)
    (h1 : (c.R - 8#64).toNat + lo ≤ a.toNat) (h2 : a.toNat < (c.R - 8#64).toNat + hi) :
    InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnwF
  show InRange (c.R - 8#64) 2808 a
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

variable {X : PCtx} {fr : List (Nat × Nat)}

/-- **The piece's writes are the handler's.** -/
theorem wp_W (H : HFrame X.d) (hfr : FrIn X fr) {p : BitVec 64} (h : WP X fr p) : X.d.W p := by
  rcases h with h | h | ⟨q, hq, hin⟩
  · exact .inl h
  · exact .inr (slot_frame H h)
  · exact .inr (hfr q hq p hin)

/-- `ExecError::new`'s ghosts beside its results are the cut's. -/
theorem gC_err {E : Env} {d : MachineData} {j : Nat} (h40 : j ≠ 40) (h42 : j ≠ 42) :
    gC [] [] errRes E d j = E.vars j := by
  have e40 : (40 == j) = false := beq_false_of_ne fun h ↦ h40 h.symm
  have e42 : (42 == j) = false := beq_false_of_ne fun h ↦ h42 h.symm
  simp only [gC, List.find?_nil, errRes, List.find?_cons, e40, e42]
  rfl

variable {k : Nat} {os : List Nat}

/-! ## The hint -/

/-- **The hint's bytes at a cut** over the frame, the segment, then `rest`, whose dirty ranges lie
in the frame's and the segment's regions: the entry's. -/
theorem hint_same (H : HandlerPre c) {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    (hd : ∀ x ∈ B.dirty, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (h17 : g 17 = c.R - 8#64) (h20 : g 20 = c.sa)
    {i : Nat} (hi : i < hintBytes) :
    st.data.dmem.get? (c.q + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.q + BitVec.ofNat 64 i) := by
  refine hA.frame _ fun h ↦ ?_
  rcases h with ⟨⟨r, lo, hi'⟩, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [regions_rs (k := k) hrs] at hb
    dsimp only at h1 h2
    rcases hd _ hq with ⟨hr, hle⟩ | ⟨hr, hle⟩ <;> dsimp only at hr hle <;> subst hr
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h17] at h1 h2
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.hint.noWrap H.frame.noWrap
        H.hint.frame (inRange_off0 hi) (reg0_frame H.toHFrame hle h1 h2)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h20] at h1 h2
      have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      have hin : InRange c.sa segBytes (c.q + BitVec.ofNat 64 i) := by
        unfold NoWrap segBytes at hnwS
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold segBytes; omega)]
        unfold segBytes
        omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.hint.noWrap hnwS
        (H.hint.seg _ List.mem_cons_self) (inRange_off0 hi) hin
  · exact h
  · exact FrameAddress.out_hint H i hi h
  · exact not_isNone_of_isSome (H.hint.mapped i hi) h

/-- **A field of the hint at a cut** whose region 2 is the hint (`hb2`), its bytes the entry's: the
load is the field's value. -/
theorem hint_load {E : Env} (hb2 : E.base 2 = c.q)
    (hsame : ∀ i < hintBytes, E.mem0.get? (c.q + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.q + BitVec.ofNat 64 i))
    {off n v : Nat} (hv : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 off) n v)
    (hn : off + n ≤ hintBytes) : E.load 2 off n = BitVec.ofNat 64 v :=
  Arith.Put.load_word hb2 (WordAt.of_agree hv fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame (off + i) (by omega))

/-! ## `ExecError::new` -/

/-- **The call of `ExecError::new` from a cut of a piece**: from `A` (the frame, the segment, then
`restA`, mapped at the entry; none born), the machine stepped to `s1` (`PF`), the call leaf `S`
writing frame bytes (`lim`), RDI the error at `192(%rsp)`, RCX the fault at `528(%rsp)` whose
tag `tag` the leaf stores, RSI the program (ghost 56): at `B` (over the frame and the segment)
with `PErr` and `QE`, or a stop entry in the call. -/
theorem err_leafG {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hE : ExecErrorNewE E X.d.rt X.d.S) (HP : PieceCore X.d) (hfr : FrIn X fr)
    {A B : Cut2} {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hAb : A.born = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s1 : SegMem GPow} {Q : SegHdrs → Prop}
    (hP : PF X fr s1 Q g st.data) (hso : s1.seg.own = X.d.s.seg.own)
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      2 ≤ r → ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hprog : g 56 = BitVec.ofNat 64 X.d.prog)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel B.i))
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] errRes A B 2 S lim errClim [] = true) (hlim : writesWithin S lim = true)
    (hlF : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808)
    (hcov : (A.dirty ++ lim ++ errClim).all (covered [] (exOf [] errRes) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    (hrcx : S.reg .rcx = some (.ptr 0 536)) (hrsi : S.reg .rsi = some (.var 56))
    {tv : Sym} (htag : ∀ i < 4, findWrite 0 (536 + i) S.mem = some (tv, i)) {tag : Nat}
    (htv : (tv.eval (A.envAt k g st.data)).toNat % 2 ^ 32 = tag) (htagLt : tag < 2 ^ 32)
    (htag5 : tag ≠ 5) (hBrs : B.rs = rs) (hBal : B.aliases = []) (hBb : B.bounds = aligned os)
    (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0) :
    Eventually E.tr (fun st2 ↦
      At2 k X.d.m0 8 (Out X.d) NoH B (PErr X.d s1 tag (QE X.d))
        (gC [] [] errRes (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, σ1, h1, tb1, hs, -⟩ := hP
  have H := HP.toHFrame
  have hreg := regions_eq (k := k) (B := A) (rest := restA) hArs hg (d := st.data)
  have hr0 : rspOf st.data = X.d.R := cut_rsp hArs hArsp hA hg
  refine err_call (Q := QE X.d) hR hF hI hE HP hA hAb (by rw [hreg]; rfl) (fun r b n hb i hi ↦ ?_)
    (hs.mono fun _ h ↦ wp_W H hfr h) hso hr0 hdf hm hpc rfl hok hlim (fun a ha ↦ ?_) hcov hrsp
    hrdi hrcx ((hm.regs .rsi _ hrsi).trans hprog) htag htv htagLt htag5
    (by rw [hBrs]; decide) hBal
    (fun d q hq ↦ bounds_ok (X := X) H.align (by
      rw [(base_rs (k := k) (B := B) (rest := []) (by rw [hBrs, List.append_nil])).1,
        gC_err (by decide) (by decide)]
      exact hg.base) hos q (by rw [hBb] at hq; exact hq))
    fun d ↦ ⟨(gC_err (by decide) (by decide)).trans hg.base,
      (gC_err (by decide) (by decide)).trans hg.sa⟩
  · rcases r with _ | _ | r
    · rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      exact H.frame.mapped i hi
    · rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · exact hmapA _ b n hb (by omega) i hi
  · obtain ⟨⟨r, lo, hi⟩, hq, b, sz, hb, hp1, hp2⟩ := ha
    obtain ⟨hr0', hhi⟩ := hlF _ hq
    dsimp only at hr0' hhi hp1 hp2
    subst hr0'
    rw [hreg] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    exact reg0_frame H hhi hp1 hp2

/-- **From the cut after `ExecError::new` to an error exit `E`** (over the frame and the segment,
RSP `R`, R15 the entry's, its dirty frame bytes the handler's writes `fw`): the handler ends
there with `ErrOut`. -/
theorem err_exitG {s1 : SegMem GPow} {tag : Nat} (H : HFrame c) {fw : BitVec 64 → Prop}
    {A E : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A (PErr c s1 tag (QE c)) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + E.i))
    (hok : edgeOk2 [] A E 2 S [] = true) (hcov : A.dirty.all (covered [] [] A E) = true)
    (hEr : E.rs = rs) (hEal : E.aliases = []) (hEb : E.bounds = aligned os)
    (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (hrsp : E.S.reg .rsp = some (.ptr 0 8)) (h15 : E.S.reg .r15 = some (.var 15))
    (hd : ∀ env : Env, env.regions[0]? = some (c.R - 8#64, 2808) →
      env.regions[1]? = some (c.sa, 272) →
      ∀ p, InLim env E.dirty p → InRange (frameReg c.R).1 (frameReg c.R).2 p → fw p) :
    At2 k c.m0 8 (Out c) NoH E (fun g _ ↦ QE c g) (gOf [] (A.envAt k g st.data)) st' ∧
      ErrOut c fw PutEach.kept s1 (ErrStored c tag) st'.data := by
  obtain ⟨⟨h17, h20⟩, -⟩ := hA.p
  have e : ∀ j, gOf [] (A.envAt k g st.data) j = g j := fun j ↦ by
    simp only [gOf, sv, List.lookup, Option.getD_none]; rfl
  have hreg := regions_rs (k := k) (B := E) (rest := []) (by rw [hEr, List.append_nil])
    (g := gOf [] (A.envAt k g st.data)) (d := st'.data)
  rw [e, e, h17, h20] at hreg
  have h0 : (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data).regions[0]? =
      some (c.R - 8#64, frameBytes + 8) := by rw [hreg]; rfl
  have h1 : (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data).regions[1]? =
      some (c.sa, 272) := by rw [hreg]; rfl
  refine err_out H hA hm hpc hok hcov (by rw [hEr]; decide) hEal
    (fun q hq ↦ bounds_ok (X := ⟨c, 0, ProverAsm.Model.Execute.wordOf 0, []⟩) H.align
      (by rw [(base_rs (k := k) (B := E) (rest := []) (by rw [hEr, List.append_nil])).1, e, h17])
      hos q (by rw [hEb] at hq; exact hq)) ⟨(e 17).trans h17, (e 20).trans h20⟩ h0 hrsp
    (fun r hr ↦ by simp only [PutEach.kept, List.mem_singleton] at hr; subst hr; exact h15)
    (hd _ h0 h1)


end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
