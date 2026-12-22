module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Leaf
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

variable [Host] {k : Nat} {r : RC}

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
  have := frame_nat P (o := 1152) (k := 192) (by decide) (by decide) hr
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
theorem Seg.call (P : r.Pre) {sc : SegMem GPow} {X : SegHdrs → Prop} {d d1 : MachineData}
    (hS : r.Seg sc X d) (hr : rspOf d = r.c.R) (hdf : d.df = false)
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
  refine ⟨hsv, hdf2, ⟨σ3, h3, tb3, ?_, hret⟩, fun p hne ↦ ?_⟩
  rotate_left
  · -- What the call changed: the segment, the callees' outer memory, or unmapped bytes.
    have hk01 : Kept r.m.dmem d1.dmem := hs1.frame.1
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
    obtain ⟨-, σ', h', tb', hrt, -, -, -, hts, -, -, hth, -, -⟩ := hp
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

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
