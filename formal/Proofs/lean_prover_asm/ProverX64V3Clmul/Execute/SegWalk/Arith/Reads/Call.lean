module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Cert
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: a call on the segment

The piece calls `over` and `grow_one` from a cut on its segment (`RC.Seg`), the walk to the call
writing only the return slot (`limR`):

- `step_slot`: the step from the piece's entry, then the return slot, is a step;
- `Seg.call`: the callee's `SegCallPre`, and its `SegCallPost` a step from the piece's entry, the
  bytes it changed the segment's, the callees' outer memory or unmapped at the entry;
- `call_step`: the call leaf to the cut after the call, from the callee's contract (`At2.callS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (out_window inLim_of)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- A call's checks include its walk's writes in `lim`. -/
theorem callOk2_lim [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- **What a call writes outside the cut's regions**: the callees' outer memory, or memory not
data memory at the piece's entry, in none of the regions of `E`. -/
@[expose] def RC.Rc [Kraken.Labels] (r : RC) (E : Env) (a : BitVec 64) : Prop :=
  (r.O a ∨ Unm r.m a) ∧
    ∀ (q : Nat) (b : BitVec 64) (n : Nat), E.regions[q]? = some (b, n) →
      ∀ i < n, b + BitVec.ofNat 64 i ≠ a

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

omit [Host] in
theorem Rc.apart [Kraken.Labels] {E : Env} {q : Nat} {b : BitVec 64} {n i : Nat}
    (hb : E.regions[q]? = some (b, n)) (hi : i < n) : ¬ r.Rc E (b + BitVec.ofNat 64 i) :=
  fun h ↦ h.2 q b n hb i hi rfl

/-- **The return slot** (`R - 8`, 8 bytes): frame bytes off the rows' area. -/
theorem slot_in (P : r.Pre) {p : BitVec 64} (hp : InRange (r.c.R - 8#64) 8 p) :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p := by
  obtain ⟨h8, e8, hnw⟩ := frame_bounds P
  have h := (ProverX64V3Clmul.Runtime.inRange_iff (show (r.c.R - 8#64).toNat + 8 ≤ 2 ^ 64 by
    rw [e8]; omega)).1 hp
  rw [e8] at h
  refine ⟨show InRange (r.c.R - 8#64) 2808 p from inRange_nat (by rw [e8]; omega) (by rw [e8]; omega),
    fun hr ↦ ?_⟩
  have := frame_nat P (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hr)
  omega

/-- **A step from the piece's entry, then the return slot**: a step. -/
theorem step_slot (P : r.Pre) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d d1 : MachineData}
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d)
    (hown : sc.seg.own = r.s.seg.own) (hr : rspOf d = r.c.R) (hdf : d.df = false)
    (hk1 : Kept d.dmem d1.dmem) (hw1 : SameOutside d.dmem d1.dmem (InRange (r.c.R - 8#64) 8)) :
    SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d1 := by
  have O := Seg.on P hs hr hdf
  have F := (Seg.frameOk P hs).1
  have hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      r.W σc hc sc tbc d d1 :=
    SegStep.of_writes (X := InRange (r.c.R - 8#64) 8) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
      O.held.live hk1 hw1 (fun p hp ↦ .inr (.inr (slot_in P hp)))
      (fun p hp ho ↦ F.notOwned p ⟨_, List.mem_singleton_self _, (slot_in P hp).1⟩ ho)
      (fun l hl i hi hp ↦ F.got l hl i hi (slot_in P hp).1)
      (O.held.agree hk1 fun p hf ↦ hw1 p fun h ↦ foot_not_frame O.held F hf (slot_in P h).1) rfl
      fun p hp ↦ mapped_byte F.mapped (slot_in P hp).1
  refine (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs hs2 hown fun p h1 h2 ↦ absurd (by
    unfold scratchRet at h1 ⊢; rw [hr, ← P.pre.rsp]; exact h1) h2).mono fun p hp ↦ hp.elim id id

/-- A callee's stack at `R - 8` is in the piece's callees' window. -/
theorem scratch_win (P : r.Pre) {d1 : MachineData} (hr1 : rspOf d1 = r.c.R - 8#64)
    {p : BitVec 64} (h : scratch d1 r.c.S p) : scratchRet r.m (r.c.S + 8) p := by
  have hT1 := P.on.rt.1.1
  have hT2 := P.on.rt.1.2.1
  rw [P.pre.rsp] at hT1 hT2
  unfold scratch at h
  rw [hr1] at h
  obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
  rw [w2] at h
  unfold scratchRet
  rw [P.pre.rsp, w1]
  omega

/-- **A call on the segment from a cut**: the machine at the cut `d` on its segment as `sc` (RSP
`R`), the walk to the call leaf `d1` writing only the return slot: the callee's `SegCallPre`, and
its `SegCallPost` to `s''` is a step from the piece's entry, the bytes it changed the segment's,
the callees' outer memory or unmapped at the entry. -/
theorem Seg.call (hF : ρ.Full) (hI : HIn ρ r.ctx) (P : r.Pre) {sc : SegMem GPow} {X : SegHdrs → Prop} {d d1 : MachineData}
    (hS : r.Seg sc X d) (hk0 : Kept r.m.dmem d.dmem) (hr : rspOf d = r.c.R) (hdf : d.df = false)
    (hr1 : rspOf d1 = r.c.R - 8#64) (hdf1 : d1.df = false) (hk1 : Kept d.dmem d1.dmem)
    (hw1 : SameOutside d.dmem d1.dmem (InRange (r.c.R - 8#64) 8)) :
    ∃ σ2 h2 tb2, X h2 ∧
      SegCallPre r.c.rt r.c.S σ2 r.c.sa h2 sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb2 d1 ∧
      ∀ {s'' : SegMem GPow} {ret : SegHdrs → MachineData → Prop} {d2 : MachineData},
        SegCallPost r.c.rt r.c.S σ2 r.c.sa h2 sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb2 s''
          (fun _ ↦ False) ret d1 d2 →
        Saved d1 d2 ∧ d2.df = false ∧ (∃ σ3 h3 tb3, SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h
          r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.W σ3 h3 s'' tb3 r.m d2 ∧ ret h3 d2) ∧
        ∀ p, d2.dmem.get? p ≠ d1.dmem.get? p →
          InRange r.c.sa segBytes p ∨ r.O p ∨ Unm r.m p := by
  obtain ⟨hown, σ2, h2, tb2, hs, hq⟩ := hS
  have O := Seg.on P hs hr hdf
  have F := (Seg.frameOk P hs).1
  have hwF : SameOutside d.dmem d1.dmem (InRange (frameReg r.c.R).1 (frameReg r.c.R).2) :=
    fun p hp ↦ hw1 p fun h ↦ hp (slot_in P h).1
  refine ⟨σ2, h2, tb2, hq, SegOn.call O F hr P.pre.align hr1 hdf1 hk1 hwF, ?_⟩
  intro s'' ret d2 hp
  have hs1 := step_slot P hs hown hr hdf hk1 hw1
  obtain ⟨σ3, h3, tb3, hsv, hdf2, hs2, hret⟩ := SegStep.of_post hp
  have hkc : Kept d1.dmem d2.dmem := by
    obtain ⟨-, -, σ', h', tb', hrt, -⟩ := hp
    exact hF.kept (hI.rt ▸ hs1.frame.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions h2.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hs1.held.live b hb).1, hin⟩) hrt.1.2
  refine ⟨⟨hsv, hkc⟩, hdf2, ⟨σ3, h3, tb3, ?_, hret⟩, fun p hne ↦ ?_⟩
  rotate_left
  · -- What the call changed: the segment, the callees' outer memory, or unmapped bytes.
    have hk01 : Kept r.m.dmem d1.dmem := hk0.trans hk1
    have hunm : (d1.dmem.get? p).isNone → Unm r.m p := fun h ↦ isNone_of_kept hk01 h
    have ownO : σ2.own p → r.O p ∨ Unm r.m p := fun h ↦ by
      rcases hs1.own h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inr (.inl h)))
    have blkO : InRegions h2.blocks p → r.O p ∨ Unm r.m p := fun ⟨b, hb, hpb⟩ ↦ by
      rcases hs1.handed b hb with h | hd
      · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
      · rcases (handed_byte hd hpb).1 with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr (.inr (.inl h)))
    obtain ⟨-, -, σ', h', tb', hrt, -, -, -, hts, -, -, hth, -, -⟩ := hp
    have hc : σ2.own p ∨ scratch d1 r.c.S p ∨
        (SegW r.c.sa h2 sc.seg r.c.pg r.c.n p ∨ False ∨ TableMem tb' p) ∨
        (d1.dmem.get? p).isNone := by
      by_contra hn
      exact hne (hrt.2.2.2.1 p hn)
    rcases hc with h | h | ((h | ⟨b, hb, hpb⟩ | ⟨kc, hkc, hko, hin⟩) | h | h | ⟨x, hx, hin⟩) | h
    · exact (ownO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · unfold scratch at h
      rw [hr1] at h
      exact .inr (.inl (.inr (.inl h)))
    · exact .inl h
    · exact (blkO ⟨b, hb, hpb⟩).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · have hown' : segOwn sc.seg kc = segOwn r.s.seg kc := by unfold segOwn; rw [hown]
      exact .inr (.inl (.inr (.inr (.inr (.inl ⟨kc, hkc, hown' ▸ hko, hin⟩)))))
    · exact h.elim
    · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl h))))))
    · -- `TABLE`'s blocks: the entry's, or handed out by the step or the call.
      cases htb1 : r.tb with
      | some y =>
        have e2 : tb2 = r.tb := hs1.table (by rw [htb1]; rfl)
        have e3 : tb' = tb2 := hts (by rw [e2, htb1]; rfl)
        exact .inr (.inl (.inr (.inr (.inr (.inr (.inr ⟨x, by
          show r.tb = some x; rw [← e2, ← e3]; exact hx, hin⟩))))))
      | none =>
        obtain ⟨b, hb, hinb⟩ := hin
        cases htb2 : tb2 with
        | some y =>
          have e3 : tb' = tb2 := hts (by rw [htb2]; rfl)
          have hbn : b ∈ tableNew r.tb tb2 := by
            rw [htb1, htb2]; rw [e3, htb2] at hx; cases hx; exact hb
          rcases (handed_byte (hs1.tableHanded b hbn) hinb).1 with h | h | h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inr h)
          · exact .inr (.inl (.inr (.inr (.inl h))))
        | none =>
          have hbn : b ∈ tableNew tb2 tb' := by rw [htb2, hx]; exact hb
          rcases (handed_byte (hth b hbn) hinb).1 with h | h | h
          · exact (ownO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
          · exact .inr (.inr (hunm h))
          · exact (blkO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · exact .inr (.inr (hunm h))
  refine (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs1 hs2 hown
    fun p h1 h2 ↦ out_window P.hf hr1 h1 h2).mono fun p hp ↦ ?_
  rcases hp with hp | hp | hp
  · exact hp
  · exact .inl (scratch_win P hr1 hp)
  · exact hp.elim

/-- **The regions of a cut over the frame, the segment and the lookup alone** were data memory at
the piece's entry. -/
theorem mapped_fs (P : r.Pre) {B : Cut2} (hrs : B.rs = rsFS ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) :
    ∀ (q : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g st.data).regions[q]? = some (b, n) →
      ∀ i < n, (r.m.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro q b n hb i hi
  rw [regions_gh (k := k) hrs hA.p.1] at hb
  have hq : q < 3 := (List.getElem?_eq_some_iff.mp hb).1
  interval_cases q <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact P.fr.mapped i hi
  · exact P.on.held.mapped _ List.mem_cons_self i hi
  · rw [(lk_facts P.hf).1 i (by simpa [lkBytes] using hi)]
    rfl

/-- **A call's memory effect at the cut after it**: a byte the call changed is in the call's own
ranges `clim`, the callees' outer memory or unmapped at the entry; one in a region of the cut
before the call (no region born, each data memory at the entry) is neither, so such a byte is
`Rc`'s. -/
theorem rc_frame {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k B Q g st) (hborn : B.born = [])
    (hmap0 : ∀ (q : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g st.data).regions[q]? = some (b, n) →
      ∀ i < n, (r.m.dmem.get? (b + BitVec.ofNat 64 i)).isSome) {d1 d2 : MachineData}
    {clim : List (Nat × Nat × Nat)} {N : BitVec 64 → Prop}
    (chg : ∀ a, d2.dmem.get? a ≠ d1.dmem.get? a →
      InLim (B.envAt k g st.data) clim a ∨ r.O a ∨ Unm r.m a) :
    SameOutside d1.dmem d2.dmem
      (fun a ↦ InLim (B.envAt k g st.data) clim a ∨ r.Rc (B.envAt k g st.data) a ∨ N a) := by
  intro a ha
  by_contra hne
  rcases chg a hne with hL | hOU
  · exact ha (.inl hL)
  · by_cases hr : ∃ (q : Nat) (b : BitVec 64) (n : Nat),
        (B.envAt k g st.data).regions[q]? = some (b, n) ∧ ∃ i < n, b + BitVec.ofNat 64 i = a
    · obtain ⟨q, b, n, hb, i, hi, rfl⟩ := hr
      rcases hOU with h | h
      · exact hA.outer q b n hb (fun h ↦ by rw [hborn] at h; cases h) i hi h
      · exact not_isNone_of_isSome (hmap0 q b n hb i hi) h
    · exact ha (.inr (.inl ⟨hOU, fun q b n hb i hi he ↦ hr ⟨q, b, n, hb, i, hi, he⟩⟩))

/-- A call's argument `trunc32` of a ghost, as `u32Arg`. -/
theorem u32_trunc {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {S : SState} {d1 : MachineData}
    (hm : Match (A.envAt k g d) S d1) {rg : Reg64} {v : Nat}
    (h : S.reg rg = some (.un .trunc .W32 (.var v))) :
    u32Arg d1 rg = ((g v).setWidth 32).toNat := by
  show ((d1.regs.get64 rg).setWidth 32).toNat = _
  rw [hm.regs rg _ h]
  show (((g v).setWidth 32).setWidth 64 |>.setWidth 32).toNat = _
  simp [BitVec.toNat_setWidth]

/-- A cut's ghosts across a call whose results are `res`: `gC`'s, the others kept. -/
theorem gC_keep {σ' : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env} {d2 : MachineData}
    {j : Nat} (hσ : σ'.lookup j = none) (hres : res.find? (fun q ↦ q.2 == j) = none) :
    gC σ' res [] env d2 j = env.vars j := by
  simp [gC, hres, sv, hσ, Sym.eval]

/-- A ghost no result of a call names is kept. -/
theorem gC_keep' {res : List (Reg64 × Nat)} {env : Env} {d2 : MachineData} {j : Nat}
    (h : res.all (·.2 != j) = true) : gC [] res [] env d2 j = env.vars j := by
  have hn : res.find? (fun q ↦ q.2 == j) = none := List.find?_eq_none.2 fun q hq ↦ by
    have := List.all_eq_true.1 h q hq
    simpa using this
  simp [gC, hn, sv, Sym.eval]

/-- **A call on the segment from a cut**, the walk's leaf calling `l` with RDI the segment's
`off` and returning to `B`, the results `res`: from the callee's contract (`post`, `ret` of the
machine at the call), the machine at `B` under `Q'`, or a stop entry. `B`'s regions past the
lookup (`more`) are `Fresh2` after the call (`hfr`). -/
theorem seg_call_fr (H : r.Hyp ρ k) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A Q g st)
    (hArs : A.rs = rsFS ++ []) (hAb : A.born = []) {more : List (Nat × Nat)}
    (hBrs : B.rs = rsFS ++ more) (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {res : List (Reg64 × Nat)}
    (hok : callOk2 [] res [] A B 3 S limR climS [] = true)
    (hcov : (A.dirty ++ limR ++ climS).all (covered [] (exOf res []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {off : Nat} (hrdi : S.reg .rdi = some (.ptr 1 off))
    (hres : ghKeys.all (fun j ↦ res.all (·.2 != j)) = true) {sc : SegMem GPow}
    {X : SegHdrs → Prop} (hS : r.Seg sc X st.data)
    {post : MachineData → SegMem GPow}
    {ret : SegHdrs → MachineData → SegHdrs → MachineData → Prop}
    (hpown : ∀ m, (post m).seg.own = sc.seg.own)
    (hsp : ∀ σ h tb m, SegCallPre r.c.rt r.c.S σ r.c.sa h sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
        tb m → reg m .rdi = r.c.sa + BitVec.ofNat 64 off → rspOf m = r.c.R - 8#64 →
      (∀ e ∈ emptyCtrls h, e ∈ emptyCtrls r.h) → sc.mem.g = r.s.mem.g → X h → Eventually ρ.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        SegCallPost r.c.rt r.c.S σ r.c.sa h sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb (post m)
          (fun _ ↦ False) (ret h m) m st.data) ∨ ρ.Stp st) ⟨m, Kraken.Labels.label! l⟩)
    (hfr : ∀ g' d2, Gh r.c r.isXor r.aa r.ab r.ac g' →
      (∀ j, res.all (·.2 != j) = true → g' j = g j) →
      (∀ rg x, res.find? (·.2 == x) = some (rg, x) → g' x = reg d2 rg) →
      rspOf d2 = r.c.R → d2.df = false →
      r.Seg (post st1.data) (fun h' ↦ ∃ h0, ret h0 st1.data h' d2) d2 → Fresh2 r.m d2 r.O B g' 3)
    (hQ : ∀ g' d2, Gh r.c r.isXor r.aa r.ab r.ac g' →
      (∀ j, res.all (·.2 != j) = true → g' j = g j) →
      (∀ rg x, res.find? (·.2 == x) = some (rg, x) → g' x = reg d2 rg) →
      r.Seg (post st1.data) (fun h' ↦ ∃ h0, ret h0 st1.data h' d2) d2 → Q' g' d2) :
    Eventually ρ.tr (fun st2 ↦ (∃ g', r.At k B Q' g' st2) ∨ ρ.Stp st2) st1 := by
  have P := H.pre
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hr : rspOf st.data = r.c.R := cut_rsp hArs hArsp hA
  obtain ⟨b0, b1, -⟩ := base_fs (k := k) hArs (g := g) (d := st.data)
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0, hg.base]
    exact BitVec.add_zero _
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨h8, e8, -⟩ := frame_bounds P
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (r.c.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hA.wf (callOk2_lim hok) p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limR, List.mem_singleton] at hq
      subst hq
      rw [regions_gh (k := k) hArs hg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact inRange_nat (by rw [e8] at h1 ⊢; omega) (by rw [e8] at h2 ⊢; omega))
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hS' : r.Seg sc (fun h ↦ (∀ e ∈ emptyCtrls h, e ∈ emptyCtrls r.h) ∧ sc.mem.g = r.s.mem.g ∧ X h) st.data := by
    obtain ⟨hown, σc, hc, tbc, hs, hX⟩ := hS
    exact ⟨hown, σc, hc, tbc, hs, hs.empty, hs.g, hX⟩
  obtain ⟨σ2, h2, tb2, ⟨he2, hg2', hX2⟩, hPc, hpost⟩ := Seg.call H.full H.hin P hS' hA.kept hr hdf hr1 hdf1 hk1 hw1
  have hrdi1 : reg st1.data .rdi = r.c.sa + BitVec.ofNat 64 off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 off = _
    rw [b1, hg.sa]
    rfl
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := B) (σ := []) (res := res)
    (resM := []) (p := 3) (cp := []) (H' := r.OutU) (P' := r.PF Q')
    (Rc := r.Rc (A.envAt k g st.data))
    (Pc := fun m ↦ SegCallPre r.c.rt r.c.S σ2 r.c.sa h2 sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb2 m ∧
      reg m .rdi = r.c.sa + BitVec.ofNat 64 off ∧ rspOf m = r.c.R - 8#64)
    (Qc := fun m m' ↦ SegCallPost r.c.rt r.c.S σ2 r.c.sa h2 sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
      tb2 (post m) (fun _ ↦ False) (ret h2 m) m m' ∧ rspOf m' = rspOf m + 8#64)
    hm hpc (fun m hm' ↦ (hsp σ2 h2 tb2 m hm'.1 hm'.2.1 hm'.2.2 he2 hg2' hX2).monoR fun _ h ↦
      h.imp (fun ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, e3, e2⟩) id) ⟨hPc, hrdi1, hr1⟩ rfl hok ?_) ?_
  · intro st2 ⟨hq, hrsp2⟩
    have hr2 : rspOf st2.data = r.c.R := by
      rw [hrsp2, hr1]
      exact BitVec.sub_add_cancel _ _
    obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, hret⟩, hchg⟩ := hpost hq
    have hgx : ∀ j, res.all (·.2 != j) = true →
        gC [] res [] (A.envAt k g st.data) st2.data j = g j := fun j hj ↦ gC_keep' hj
    have hg2 : Gh r.c r.isXor r.aa r.ab r.ac (gC [] res [] (A.envAt k g st.data) st2.data) := by
      simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hres
      obtain ⟨h17, h20, h56, h57, h58, h59, h62⟩ := hres
      exact ⟨(hgx 17 h17).trans hg.base, (hgx 20 h20).trans hg.sa, (hgx 56 h56).trans hg.aa,
        (hgx 57 h57).trans hg.ab, (hgx 58 h58).trans hg.ac, (hgx 59 h59).trans hg.tag,
        (hgx 62 h62).trans hg.lk⟩
    have hgr : ∀ rg x, res.find? (·.2 == x) = some (rg, x) →
        gC [] res [] (A.envAt k g st.data) st2.data x = reg st2.data rg := fun rg x h ↦ by
      simp only [gC, h]
    have hSeg : r.Seg (post st1.data) (fun h' ↦ ∃ h0, ret h0 st1.data h' st2.data) st2.data :=
      ⟨(hpown _).trans hS.1, σ3, h3, tb3, hs3, h2, hret⟩
    refine ⟨⟨rc_frame hA hAb (mapped_fs P hArs hA) fun a hne ↦ ?_, fun a h ↦ h.1,
      fun q b n hb i hi ↦ Rc.apart hb hi, hsv.2, fun rg hrg ↦ hsv.1 rg hrg⟩,
      (fun _ h ↦ by cases h), hfr _ _ hg2 hgx hgr hr2 hdf2 hSeg, no_al hBal,
      bounds_of P hBrs hBb hg2, fun a ha ↦ ?_, hg2, hdf2, hQ _ _ hg2 hgx hgr hSeg⟩
    · rcases hchg a hne with h | h | h
      · have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
        have hS' := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
        exact .inl (inLim_of (by rw [regions_gh (k := k) hArs hg]; rfl) (by omega) (by omega))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rcases ha with ha | ha
      · exact .inl (covered_all (gC_gok [] res [] _ _) hcov ha)
      · exact .inr (.inl ha)
  · intro st2 h
    exact .done _ (h.imp (fun h ↦ ⟨_, h⟩) id)

/-- **A call on the segment from a cut**, the walk's leaf calling `l` with RDI the segment's
`off` and returning to `B`, the results `res`: from the callee's contract (`post`, `ret` of the
machine at the call), the machine at `B` under `Q'`, or a stop entry: `seg_call_fr`, `B` over the
frame, the segment and the lookup alone. -/
theorem seg_call (H : r.Hyp ρ k) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A Q g st)
    (hArs : A.rs = rsFS ++ []) (hAb : A.born = []) (hBrs : B.rs = rsFS ++ [])
    (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {res : List (Reg64 × Nat)}
    (hok : callOk2 [] res [] A B 3 S limR climS [] = true)
    (hcov : (A.dirty ++ limR ++ climS).all (covered [] (exOf res []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {off : Nat} (hrdi : S.reg .rdi = some (.ptr 1 off))
    (hres : ghKeys.all (fun j ↦ res.all (·.2 != j)) = true) {sc : SegMem GPow}
    {X : SegHdrs → Prop} (hS : r.Seg sc X st.data)
    {post : MachineData → SegMem GPow}
    {ret : SegHdrs → MachineData → SegHdrs → MachineData → Prop}
    (hpown : ∀ m, (post m).seg.own = sc.seg.own)
    (hsp : ∀ σ h tb m, SegCallPre r.c.rt r.c.S σ r.c.sa h sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
        tb m → reg m .rdi = r.c.sa + BitVec.ofNat 64 off → rspOf m = r.c.R - 8#64 →
      (∀ e ∈ emptyCtrls h, e ∈ emptyCtrls r.h) → sc.mem.g = r.s.mem.g → X h → Eventually ρ.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        SegCallPost r.c.rt r.c.S σ r.c.sa h sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb (post m)
          (fun _ ↦ False) (ret h m) m st.data) ∨ ρ.Stp st) ⟨m, Kraken.Labels.label! l⟩)
    (hQ : ∀ g' d2, Gh r.c r.isXor r.aa r.ab r.ac g' →
      (∀ j, res.all (·.2 != j) = true → g' j = g j) →
      (∀ rg x, res.find? (·.2 == x) = some (rg, x) → g' x = reg d2 rg) →
      r.Seg (post st1.data) (fun h' ↦ ∃ h0, ret h0 st1.data h' d2) d2 → Q' g' d2) :
    Eventually ρ.tr (fun st2 ↦ (∃ g', r.At k B Q' g' st2) ∨ ρ.Stp st2) st1 :=
  seg_call_fr H hA hArs hAb hBrs hBb hBal hArsp hm hpc hok hcov hrsp hrdi hres hS hpown hsp
    (fun _ _ _ _ _ _ _ _ ↦ fresh2_none (by rw [hBrs]; decide)) hQ

/-- **A call of `over` from a cut** (RDI the segment, ESI the cell `c` the ghost `v` holds,
RAX the result ghost `x`): the machine at `B` on its segment as `over c`'s, the bucket of `c`
at the ghost `x`, or a stop entry. -/
theorem over_call (H : r.Hyp ρ k) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A Q g st)
    (hArs : A.rs = rsFS ++ []) (hAb : A.born = []) (hBrs : B.rs = rsFS ++ [])
    (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) {x v : Nat}
    (hok : callOk2 [] [(.rax, x)] [] A B 3 S limR climS [] = true)
    (hcov : (A.dirty ++ limR ++ climS).all (covered [] (exOf [(.rax, x)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hrsi : S.reg .rsi = some (.un .trunc .W32 (.var v)))
    (hx : ghKeys.all (fun j ↦ [((.rax : Reg64), x)].all (·.2 != j)) = true) {sc : SegMem GPow}
    {X : SegHdrs → Prop} (hS : r.Seg sc X st.data) (hsr : SegMem.SameRanges r.s sc) {c : Nat} (hc : ((g v).setWidth 32).toNat = c)
    (hQ : ∀ g' d2, Gh r.c r.isXor r.aa r.ab r.ac g' → (∀ j, j ≠ x → g' j = g j) →
      r.Seg (sc.over c).2 (fun h ↦ OverF sc c x g' h d2) d2 → Q' g' d2) :
    Eventually ρ.tr (fun st2 ↦ (∃ g', r.At k B Q' g' st2) ∨ ρ.Stp st2) st1 := by
  have hc1 : u32Arg st1.data .rsi = c := (u32_trunc hm hrsi).trans hc
  refine seg_call H hA hArs hAb hBrs hBb hBal hArsp hm hpc hok hcov hrsp (off := 0) hrdi hx hS
    (post := fun m ↦ (sc.over (u32Arg m .rsi)).2)
    (ret := fun _ m h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
      h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
      CellAt m'.dmem (reg m' .rax) (sc.over (u32Arg m .rsi)).1)
    (fun m ↦ (ProverX64V3Clmul.Execute.SegWalk.ReadK.over_fields sc _).2.1)
    (fun σ h tb m hPc hrdi' hr he hg _ ↦ by
      have e : reg m .rdi = r.c.sa := by
        rw [hrdi', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hsp := H.over σ h sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tb m
      beta_reduce at hsp
      rw [e] at hsp
      exact hsp ⟨hPc, H.hin.segIn hr hsr.1 hsr.reads hg he⟩)
    fun g' d2 hg' hkeep hres hS' ↦ hQ g' d2 hg' (fun j hj ↦ hkeep j (by simp [Ne.symm hj])) ?_
  have hx' : g' x = reg d2 .rax := hres .rax x (by simp)
  rw [hc1] at hS'
  obtain ⟨hown, σ3, h3, tb3, hs3, -, i, hi, hf, hkey, hrax, hcell⟩ := hS'
  exact ⟨hown, σ3, h3, tb3, hs3, ⟨i, hi, hf, hkey, by rw [hx', hrax]⟩,
    by rw [hx']; exact hcell⟩

/-- **The pending counts' `grow_one` from a cut** (RDI the segment's `48`): the machine at `B`
on its segment as before, in tables whose pending counts have room, or a stop entry. `hfit`: the new layout is valid, if the run needs it. -/
theorem grow_call (H : r.Hyp ρ k) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : r.At k A Q g st)
    (hArs : A.rs = rsFS ++ []) (hAb : A.born = []) (hBrs : B.rs = rsFS ++ [])
    (hBb : B.bounds = bds) (hBal : B.aliases = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call pendGrowLabel B.i))
    (hok : callOk2 [] [] [] A B 3 S limR climS [] = true)
    (hcov : (A.dirty ++ limR ++ climS).all (covered [] (exOf [] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 48))
    {sc : SegMem GPow} {X : SegHdrs → Prop} (hS : r.Seg sc X st.data)
    (hfit : ∀ h, X h → AnyStop ρ ∨ ProverX64V3Clmul.Runtime.GrowFits 8 h.x.pending)
    (hQ : ∀ g' d2, Gh r.c r.isXor r.aa r.ab r.ac g' → (∀ j, g' j = g j) →
      r.Seg sc (fun h ↦ sc.seg.pending.size < h.x.pending.cap.toNat) d2 → Q' g' d2) :
    Eventually ρ.tr (fun st2 ↦ (∃ g', r.At k B Q' g' st2) ∨ ρ.Stp st2) st1 :=
  seg_call H hA hArs hAb hBrs hBb hBal hArsp hm hpc hok hcov hrsp (off := 48) hrdi (by decide) hS
    (post := fun _ ↦ sc) (ret := fun h0 _ h' _ ↦ GrownVec .pending h0 sc.seg h')
    (fun _ ↦ rfl)
    (fun σ h tb m hPc hrdi' hr _ hg hX ↦ growVec_seg .pending H.grow σ r.c.sa h sc r.c.pg r.c.pgt r.c.ga r.c.n
      r.c.gh tb m ⟨⟨hPc, hrdi'⟩, H.hin.growIn (H.pre.on.held.disj.1 _ List.mem_cons_self) hr .pending hrdi' hPc.toSegOn hg (hfit h hX)⟩)
    fun g' d2 hg' hkeep _ hS' ↦ hQ g' d2 hg' (fun j ↦ hkeep j rfl) (by
      obtain ⟨hown, σ3, h3, tb3, hs3, h0, y, rfl, -, hlt⟩ := hS'
      exact ⟨hown, σ3, _, tb3, hs3, by simpa [SegVec.setHdr, SegVec.len] using hlt⟩)

/-- **On to a cut's goal**: from the machine at `B` under `Q`, or a stop entry. -/
theorem cont {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} (hB : r.From ρ k B Q)
    {st1 : MachineState}
    (h : Eventually ρ.tr (fun st2 ↦ (∃ g', r.At k B Q g' st2) ∨ ρ.Stp st2) st1) :
    Eventually ρ.tr (r.Goal ρ k) st1 :=
  h.bindR fun st2 h ↦ h.elim (fun ⟨g', h⟩ ↦ hB g' st2 h) fun h ↦ .done _ (.inr h)

/-- The cell `aa` in R12D's ghost. -/
theorem ghost_aa (P : r.Pre) {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st) :
    ((g 12).setWidth 32).toNat = r.aa := by
  have h : g 12 = reg r.m .r12 := hA.fixed.regs .r12
  rw [h]
  exact P.pre.r12

/-- The cell `ab` in EBP's ghost. -/
theorem ghost_ab (P : r.Pre) {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st) :
    ((g 7).setWidth 32).toNat = r.ab := by
  have h : g 7 = reg r.m .rbp := hA.fixed.regs .rbp
  rw [h]
  exact P.pre.rbp

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
