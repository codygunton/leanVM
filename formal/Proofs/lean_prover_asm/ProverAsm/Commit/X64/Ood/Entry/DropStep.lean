module

public import ProverAsm.Commit.X64.Ood.Entry.Lend
public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Layout.X64.Build.Size.Spec
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# `drop_glue::<Trace>` and `committed_size` in `prove_execution`, as quiet pieces

- `drop_quiet` (directives 2656 to 2658): the call of `drop_glue::<Trace>` is quiet for the state in which the runtime
  already has the trace's blocks (`lend`). RSP and the callee-saved registers are kept.
- `quiet_of_size` (directives 2658 to 2950): `Witness::committed_size` is quiet. It writes one slot of the frame.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TraceAt traceBlocks DropTraceSpecNoStop DropTracePre DropTracePost DropTracePostHole
  dropTraceLabel)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The walk to the call -/

/-- Directive 2656. Region 0 is the frame with the return slot below it. -/
def cDrop : Cut2 where
  i := 2656
  ret := 2658
  rs := [(18, 2896)]
  regs := (.rsp, .ptr 0 8) :: [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r ↦ (r, .var r.idx)
  words := []

sym_walk wDrop := run code [] [2658] cDrop.i cDrop.S

theorem wDrop_ok : wDrop.S0.reg .rdi = some (.ptr 0 544) ∧ wDrop.S0.reg .rsp = some (.ptr 0 0) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wDrop.S0.reg r = some (.var r.idx)) ∧
    writesWithin wDrop.S0 [(0, 0, 8)] = true := by
  decide +kernel

/-- The ghosts: the registers, and the base of the frame's region. -/
def gDrop (m : MachineData) (j : Nat) : BitVec 64 := if j < 18 then fixedG m 0 j else Fragment.fragBase m

/-- The header of a `Vec` with no block. -/
abbrev noVec : VecHdr := ⟨0, 0⟩

theorem no_slots : SlotsOk [] := ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem mem_foldl_erase {b : BitVec 64 × Nat} : ∀ (bs l : List (BitVec 64 × Nat)), l.Nodup →
    (b ∈ bs.foldl List.erase l ↔ b ∈ l ∧ b ∉ bs)
  | [], l, _ => by simp
  | c :: bs, l, h => by
    rw [List.foldl_cons, mem_foldl_erase bs _ (h.erase c), h.mem_erase_iff, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem live_nodup {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup :=
  h.2.1.imp_of_mem fun {a b} ha _ hap he => by
    subst he
    have := (h.2.2 a ha).2.2.2.2.1
    unfold Apart at hap
    omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m d : MachineData}

/-- The runtime's facts after a change of memory off its bytes and its GOT slots. -/
theorem rt_keep (h : RtPre rt S σ m) (hk : Kept m.dmem d.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem d.dmem W) (hW : ∀ q, W q → ¬ σ.own q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem := by
  obtain ⟨-, h2, h3, -, h5, -⟩ := h
  exact ⟨rt.inv_frame σ _ _ h2 fun q hq => hs q fun hw => hW q hw hq,
    ⟨h3.1, h3.2.1, fun b hb => ⟨fun i hi => hk _ ((h3.2.2 b hb).1 i hi), (h3.2.2 b hb).2⟩⟩,
    ⟨fun l hl => ⟨(h5.1 l hl).1.of_agree fun i hi => hs _ (hg l hl i hi), (h5.1 l hl).2⟩, h5.2⟩⟩

/-- **`committed_size` is quiet.** -/
theorem quiet_of_size {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {rs ro : List (BitVec 64 × Nat)}
    (hRt : RtPre rt S σ m) (hS : 8 ≤ S) (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro)
    (hK : ProverAsm.Layout.X64.Committed.Keep m d) : Quiet rt S σ [(192, 32)] noVec m σ d := by
  have hf : ∀ q, InRange (frameAt m 192) 32 q → Fragment.InFrag m 2888 q := fun q hq =>
    hF.inFrag_slot (o := 192) (n := 32) (by decide) hq
  obtain ⟨h1, h2, h3⟩ := rt_keep hRt hK.saved.2 hK.same (fun q hq => (hF.byte (hf q hq)).1)
    fun l hl i hi hq => hF.gotApart l hl i hi (hf _ hq)
  refine ⟨hK.rsp, h1, h2, h3, ⟨rfl, rfl⟩, fun _ h => h, fun _ h => .inl h, fun _ h => (by cases h), fun _ h => .inl h,
    fun _ h => (by cases h), fun q _ h => hK.saved.2 q h, fun q _ hn => ?_, fun q hq => hK.same q fun hs =>
      hq (.inr (.inr (.inr ⟨_, List.mem_singleton_self _, hs⟩)))⟩
  rw [hK.same q fun hs => ?_]
  · exact hn
  · exact not_none_of_some (hF.isSome hRt.1 hS (hf q hs)) hn

end

/-! ## `drop_glue::<Trace>` -/

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {rs ro : List (BitVec 64 × Nat)} {m : MachineData} {k : Nat}

/-- **The call of `drop_glue::<Trace>` at 2656** returns to 2658, or the machine stops. The memory, the runtime and the
live blocks are as after a quiet piece from the state in which the runtime already has the trace's blocks; they are
erased from the live list. -/
theorem drop_quiet_live (hp : Placed code k) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S)
    (hRt : RtPre rt S σ m) (hal : (rspOf m).toNat % 16 = 0)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (hdf : m.df = false)
    (htr : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n)
    (hreg : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536)))
    (hlive : ∀ b ∈ traceBlocks m.dmem (frameAt m 536), b ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2658) ∧ ∃ σ',
      Quiet (lendRt rt (traceBlocks m.dmem (frameAt m 536))) S (lend σ (traceBlocks m.dmem (frameAt m 536))) [] noVec m
        σ' st.data ∧
      rt.Inv σ' st.data.dmem ∧ st.data.df = false ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m r) ∧
      σ'.live = (traceBlocks m.dmem (frameAt m 536)).foldl List.erase σ.live)
      ⟨m, Host.addrOf (k + 2656)⟩ := by
  obtain ⟨tr, bc, n, htr⟩ := htr
  have hS : 8 ≤ S := by omega
  have hstk := hRt.1
  have h8 := hF.1
  have hbase : Fragment.fragBase m + BitVec.ofNat 64 8 = rspOf m := BitVec.sub_add_cancel _ _
  -- the walk
  have hregs : (cDrop.envAt k (gDrop m) m).regions = [(Fragment.fragBase m, 2896)] := rfl
  have h0 : (cDrop.envAt k (gDrop m) m).base 0 = Fragment.fragBase m := rfl
  have hwf : (cDrop.envAt k (gDrop m) m).WFRo := by
    refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' _ hne hb hb' => ?_⟩
    · rw [hregs] at hb
      match r, hb with
      | 0, hb => cases hb; exact hF.noWrap
      | _ + 1, hb => cases hb
    · rw [hregs] at hb
      match r, hb with
      | 0, hb => cases hb; exact hF.mapped hstk hS
      | _ + 1, hb => cases hb
    · rw [hregs] at hb hb'
      match r, r', hb, hb' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, _ + 1, _, hb' => cases hb'
      | _ + 1, _, hb, _ => cases hb
  have hgreg : ∀ r : Reg64, gDrop m r.idx = reg m r := fun r => by
    unfold gDrop
    rw [ite_eq_left (by cases r <;> decide)]
    exact fixedG_reg m 0 r
  have hM : Match (cDrop.envAt k (gDrop m) m) cDrop.S m := by
    refine Cut2.match_of (fun q hq => ?_) (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
      (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq)) fun _ hq => (by cases hq)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hbase.symm
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
      exact (hgreg r).symm
  obtain ⟨o1, o2, o3, o4⟩ := wDrop_ok
  refine walk_then hp wDrop hwf ⟨rfl, trivial⟩ rfl hM ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrsp1 : rspOf st1.data = Fragment.fragBase m := (hm.regs _ _ o2).trans (BitVec.add_zero _)
  have hrdi1 : reg st1.data .rdi = frameAt m 536 := by
    refine (hm.regs _ _ o1).trans ?_
    show Fragment.fragBase m + BitVec.ofInt 64 544 = _
    exact Fragment.fragBase_add m (j := 544) (by decide)
  have hsav1 : ∀ r, calleeSaved r = true → reg st1.data r = reg m r := fun r hr => by
    have hr' : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      cases r <;> first | exact absurd hr (by decide) | simp
    exact (hm.regs _ _ (o3 r hr')).trans (hgreg r)
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) := fun q hq => by
    refine hm.sameOutside_within hwf o4 q fun ⟨lim, hl, b, sz, hb, h5, h6⟩ => hq ?_
    obtain rfl := List.mem_singleton.mp hl
    have hb : some (Fragment.fragBase m, 2896) = some (b, sz) := hb
    cases hb
    have hnw := hF.noWrap
    unfold NoWrap at hnw
    dsimp only at h5 h6
    rw [inRange_iff (by omega)]
    omega
  -- the return slot is of the stack and of the frame
  have hslotS : ∀ q, InRange (Fragment.fragBase m) 8 q → scratchRet m S q := fun q hq => by
    have h1 := hstk.1
    have h2 := hstk.2.1
    have hsub := Fragment.sub_toNat h1
    have hfb := Fragment.fragBase_toNat h8
    rw [inRange_iff (by omega)] at hq
    unfold scratchRet
    rw [inRange_iff (by omega)]
    omega
  have hslotF : ∀ q, InRange (Fragment.fragBase m) 8 q → Fragment.InFrag m 2888 q := fun q hq =>
    Nat.lt_of_lt_of_le hq (by decide)
  obtain ⟨i1, i2, i3⟩ := rt_keep hRt hk1 hs1 (fun q hq => (hF.byte (hslotF q hq)).1)
    fun l hl i hi hq => hF.gotApart l hl i hi (hslotF _ hq)
  have hRt1 : RtPre rt Sd σ st1.data := Fragment.callee_rtPre hRt hSd hrsp1 hk1 i1 i2 i3 fun _ h => .inl h
  have hoffS := Fragment.not_scratchRet_of_offStacks hstk fun r hr => (hreg.1 r hr).1
  have hcong := htr.congr (d' := st1.data.dmem) fun q hq => hs1 q fun hq' => by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact hoffS q ⟨_, List.mem_cons_self, hq⟩ (hslotS q hq')
    · exact hoffS q ⟨b, List.mem_cons_of_mem _ hb, hq⟩ (hslotS q hq')
  have hmapT : Mapped m.dmem (frameAt m 536) 224 := fun i hi =>
    hF.isSome hstk hS (hF.inFrag_slot (o := 536) (n := 224) (by decide) (inRange_add _ hi))
  generalize hbs : traceBlocks m.dmem (frameAt m 536) = bs at *
  have hPre : DropTracePre rt Sd σ st1.data := by
    unfold DropTracePre
    dsimp only
    rw [hrdi1, hcong.2]
    exact ⟨hRt1, .of (by rw [hrsp1, Fragment.fragBase_toNat hF.1]; have := hF.1; omega) (hm.df.trans hdf), ⟨tr, bc, n, hcong.1⟩, fun i hi => hk1 _ (hmapT i hi),
      ⟨fun r hr => ⟨(hreg.1 r hr).1.callee hstk hSd hrsp1, (hreg.1 r hr).2⟩, hreg.2⟩,
      fun b hb => ⟨hlive b hb, (i2.2.2 b (hlive b hb)).1, (i2.2.2 b (hlive b hb)).2.1⟩⟩
  refine call_leafS (l := dropTraceLabel) (Stp := fun _ => False) hpc
    (fun d hd => (hdrop σ d hd).mono fun _ hs => .inl hs)
    hPre (fun st2 hpc2 hsp2 hq => ?_) fun _ hs => hs.elim
  unfold DropTracePostHole DropTracePost at hq
  dsimp only at hq
  rw [hrdi1, hcong.2] at hq
  obtain ⟨⟨σ', ⟨p1, p2, p3, p4, p5, p6, p7⟩, hlv, hdf2⟩, hhole⟩ := hq
  have hnd := live_nodup hRt.2.2.1
  have hnone : ∀ q, (st1.data.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq => by
    cases hg : m.dmem.get? q with
    | none => rfl
    | some v => exact absurd hq (not_none_of_some (hk1 q (by rw [hg]; rfl)))
  refine .done _ ⟨hpc2, σ', ⟨?_, .inl p2, p3, p6, p7, fun b hb => ?_, fun b hb => .inl ?_,
    fun _ h => (by cases h), fun q hq => ?_, fun _ h => (by cases h), fun q hq h => p1.2 q hq (hk1 q h),
    fun q hq hn => hhole q hq ?_,
    fun q hq => ?_⟩, p2, hdf2, fun r hr => (p1.1 r hr).trans (hsav1 r hr), hlv⟩
  · rw [hsp2, hrsp1]
    exact hbase
  · rw [hlv]
    exact (mem_foldl_erase _ _ hnd).mpr (mem_lend.mp hb)
  · rw [hlv] at hb
    exact mem_lend.mpr ((mem_foldl_erase _ _ hnd).mp hb)
  · rcases p5 q hq with h | h | h
    · exact .inl (.inl h)
    · exact .inr (hnone q h)
    · exact .inl (.inr h)
  · rw [hs1 q fun h => not_none_of_some (hF.isSome hstk hS (hslotF q h)) hn]
    exact hn
  · refine (p4 q ?_).trans (hs1 q fun h => hq (.inr (.inr (.inl (hslotS q h)))))
    rintro (h | h | h | h)
    · exact hq (.inl (.inl h))
    · exact hq (.inr (.inr (.inl (Fragment.callee_scratchRet hstk hSd hrsp1 (Nat.lt_add_right 8 h)))))
    · exact hq (.inl (.inr h))
    · exact hq (.inr (.inl (hnone q h)))

/-- **The call of `drop_glue::<Trace>` at 2656** returns to 2658, or the machine stops. The memory, the runtime and the
live blocks are as after a quiet piece from the state in which the runtime already has the trace's blocks. -/
theorem drop_quiet (hp : Placed code k) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S) (hRt : RtPre rt S σ m) (hal : (rspOf m).toNat % 16 = 0)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) (hdf : m.df = false)
    (htr : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n)
    (hreg : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536)))
    (hlive : ∀ b ∈ traceBlocks m.dmem (frameAt m 536), b ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2658) ∧ ∃ σ',
      Quiet (lendRt rt (traceBlocks m.dmem (frameAt m 536))) S (lend σ (traceBlocks m.dmem (frameAt m 536))) [] noVec m
        σ' st.data ∧
      rt.Inv σ' st.data.dmem ∧ st.data.df = false ∧ ∀ r, calleeSaved r = true → reg st.data r = reg m r)
      ⟨m, Host.addrOf (k + 2656)⟩ :=
  (drop_quiet_live hp hdrop hSd hRt hal hF hdf htr hreg hlive).mono fun _ ⟨h, σ', h1, h2, h3, h4, _⟩ ↦
    ⟨h, σ', h1, h2, h3, h4⟩

end

end

#guard_axioms quiet_of_size
#guard_axioms drop_quiet_live
#guard_axioms drop_quiet

end ProverAsm.Commit.X64.Ood.Entry
