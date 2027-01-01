module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Main.Malloc

/-!
# `driftsort_main`: the call of `drift::sort`

`ds_step`: `drift::sort` by its contract in lazy mode (`DriftSpec … false`, which covers both modes:
the eager flag only narrows the calls it makes). Its regions: the slice (`InV`) and the scratch (the
frame's 128 entries above the callee's return slot, `FrHi`, or the block, `InBuf`), apart as their
kinds are. It writes the slice and the scratch: the frame's scratch is the callee's range
`(0, 32, 4128)` of the frame's region.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Main

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Isa.FieldKVec2
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

set_option Elab.async false

@[expose] public section

sym_walk wDs := run code (jumpTable code) cuts ds.i ds.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {xs : List Ent}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The call of `drift::sort`**: the slice a permutation of `xs`, at `rd`. -/
theorem ds_step (hp : Placed code k) (hdrift : DriftSpec rt Sr false) (hSr : Sr + 4176 ≤ S)
    (hpre : Pre rt S σ0 xs m0)
    (hA : At2 k m0 4176 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 4176 (Out σ0 S m0) Hp rd (PRd rt σ0 m0 xs) g' st' (rtRel σ0.own)) st := by
  have hS : 4176 ≤ S := by omega
  obtain ⟨hdf, h20, hv, hh, σ, hrt, hscr⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4176) (by omega)
  have hn := pre_n hpre
  have hnpos := hpre.2.2.2.1
  have hn14 := hpre.2.2.2.2.1
  have h17 := base17 hA
  have hb0 : (ds.envAt k g st.data).regions[0]? = some (g 17, 4184) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDs ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 4176 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (ds.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, h17]
    exact BitVec.add_zero _
  have hrt1 : RtAt rt σ0 m0 σ st1.data :=
    rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hrt
  have hv1 := v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) rfl hv
  have hrdi : reg st1.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) rfl).trans (hA.fixed.regs .rdi)
  have hrsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi (.var 4) rfl).trans (hA.fixed.regs .rsi)
  have hrdx : reg st1.data .rdx = g 23 := hm.regs .rdx (.var 23) rfl
  have hrcx : reg st1.data .rcx = g 21 := hm.regs .rcx (.var 21) rfl
  -- the scratch: its bytes of one kind, data memory, not wrapping; its size
  have hscrK : ∃ p, (p = 0 ∨ p = 2) ∧
      ∀ i < 32 * (g 21).toNat, Kind σ0 S m0 σ (g 23 + BitVec.ofNat 64 i) p := by
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · refine ⟨0, .inl rfl, fun i hi => ?_⟩
      show FrHi m0 _
      rw [e21] at hi
      unfold FrHi
      rw [e23, h17, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by rw [hF]; omega), hF]
      omega
    · exact ⟨2, .inr rfl, fun i hi => (hnb.2.2 i (by rw [e21] at hi; exact hi))⟩
  have hscrNW : NoWrap (g 23) (32 * (g 21).toNat) := by
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · unfold NoWrap; rw [e21, e23, h17, toNat_add_ofNat _ _ (by rw [hF]; omega), hF]; omega
    · rw [e21]; exact hnb.2.1
  have hscrM : Mapped st1.data.dmem (g 23) (32 * (g 21).toNat) := by
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · intro i hi
      rw [e21] at hi
      have ha : (g 23 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 4176 + (32 + i) := by
        rw [e23, h17, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by rw [hF]; omega), hF]
      obtain ⟨hm', ho', -⟩ := frame_ok hpre hS (a := g 23 + BitVec.ofNat 64 i) (by omega) (by omega)
      exact hk0.getRt ho' hm'
    · rw [e21]; exact fun i hi => hk1 _ (hnb.1 i hi)
  have hk : xs.length - xs.length / 2 ≤ (g 21).toNat ∧ 32 ≤ (g 21).toNat := by
    have := rN_half xs.length
    rcases hscr with ⟨h, -, e21, -⟩ | ⟨h, e21, -⟩ <;> omega
  obtain ⟨p, hp02, hscrk⟩ := hscrK
  have hp4 : p < 4 := by omega
  -- the regions
  have hVk : ∀ i < 32 * xs.length, Kind σ0 S m0 σ (reg m0 .rdi + BitVec.ofNat 64 i) 3 := fun i hi => by
    show InV m0 _
    have hnw := (v_facts hpre).2.1
    unfold NoWrap at hnw
    rw [inV_iff hpre, toNat_add_ofNat _ _ (by omega)]; omega
  have hoff := fun {b : BitVec 64} {n q : Nat} (hq : q < 4) (hn0 : 0 < n) (hnw : NoWrap b n)
    (hkq : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) q) =>
    kind_offStack hpre hS hSr hrt1 hrsp hq hn0 hnw hkq
  have hvo := hoff (q := 3) (by decide) (by omega) (v_facts hpre).2.1 hVk
  have hso := hoff hp4 (by omega) hscrNW hscrk
  have hregs : Regions σ st1.data Sr [(reg m0 .rdi, 32 * xs.length), (g 23, 32 * (g 21).toNat)] := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hvo.1, hvo.2, hpre.2.2.2.2.2.2.2.1⟩
      · exact ⟨hso.1, hso.2, kind_gotApart hpre hS hp02 hscrk⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ProverAsm.Bus.X64.LayoutOf.StackOffsets.apart_of_disj (by omega) (by omega) hVk hscrk
        (kind_disj hpre hS (by omega) (by decide) hp4)
  have hPc : DriftPre rt Sr σ false xs st1.data := by
    refine ⟨callee_rtPre hpre hSr hrsp hk0 hrt1, by call_rule (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf,
      by rw [hrdi]; exact hv1, by rw [hrsi]; exact hn, hnpos, hn14, by rw [hrdx, hrcx]; exact hscrM,
      by rw [hrcx]; exact hk.1, by rw [hrcx]; exact hk.2, fun h => absurd h (by decide),
      by rw [hrdi, hrdx, hrcx]; exact hregs, by rw [hrdi]; exact hpre.2.2.2.2.2.2.2.2⟩
  -- what the call writes: the slice, the scratch
  have hscrG : ∀ a, InRange (reg st1.data .rdx) (32 * (reg st1.data .rcx).toNat) a →
      InLim (ds.envAt k g st.data) [(0, 32, 4128)] a ∨ InBuf σ0 m0 σ a := fun a h => by
    rw [hrdx, hrcx] at h
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Bus.X64.LayoutOf.StackOffsets.inRange_elim h
    rcases hscr with ⟨-, e23, e21, -⟩ | ⟨-, e21, -, -, hnb⟩
    · refine .inl ⟨_, List.mem_singleton_self _, g 17, 4184, hb0, ?_, ?_⟩ <;>
        rw [e21] at hi <;>
        rw [e23, h17, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by rw [hF]; omega), hF] <;>
        simp only <;> omega
    · exact .inr (hnb.2.2 i (by rw [e21] at hi; exact hi))
  have hvG : ∀ a, InRange (reg st1.data .rdi) (32 * xs.length) a → InV m0 a := fun a h => by
    unfold InV; rwa [hrdi, ← hn] at h
  have hmap : ∀ r b n, (ds.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome := fun r b n hr i hi =>
    hk1 _ (hA.wf.mapped r b n hr i hi)
  refine Eventually.mono (At2.call hA hm hpc (hdrift σ xs) hPc rfl
    (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 4176)]) (clim := [(0, 32, 4128)])
    (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InV m0 a ∨ InBuf σ0 m0 σ a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨ys, hpost, hys, hperm, hdf2, hh2, _⟩
  have hno : ∀ p, SlScr st1.data xs.length p → ¬σ.own p := fun p h => by
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Bus.X64.LayoutOf.StackOffsets.inRange_elim h
      rw [hrdi]; exact hvo.2 i hi
    · rw [hrdx, hrcx] at h
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Bus.X64.LayoutOf.StackOffsets.inRange_elim h
      exact hso.2 i hi
  refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_, fun r b n hr i hi h => ?_,
      hpost.keep.map_rt fun a h => ⟨.inl h, hrt1.2.2 a h⟩, hpost.1.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => (h : False).elim),
    hdf2, h20, ⟨ys, hperm, by rw [← hrdi]; exact hys⟩,
    (hh.trans (hole_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide))).trans hh2, σ,
    ⟨hpost.2.1, ⟨hpost.2.2.1, hrt1.call hpost⟩, fun a h => ?_⟩, ?_⟩
  · -- the footprint
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases h with h | h
      · exact .inr (.inl (.inr (.inr (.inl (hvG a h)))))
      · rcases hscrG a h with h | h
        · exact .inl h
        · exact .inr (.inl (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inl (.inr (.inr (.inr (.inr h)))))
  · -- in the outer memory
    rcases h with h | h | h | h | h
    · exact (hrt1.2.2 a h).imp_left .inl
    · exact .inl (callee_scratch hpre hSr hrsp h).1
    · exact .inl (.inr (.inr h))
    · exact h.1.imp_left .inl
    · exact (hk0.isNoneRt h).imp_left .inl
  · -- apart from the cut's regions
    rcases h with h | h | h | h | h
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := fun _ => False) (fun _ h => h.elim)
        r b n hr i hi (.inl h)
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := fun _ => False) (fun _ h => h.elim)
        r b n hr i hi (.inr (.inl h))
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := InV m0) (fun _ h => .inr (.inr h))
        r b n hr i hi (.inr (.inr h))
    · exact call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (G := InBuf σ0 m0 σ)
        (fun _ h => h.1.elim .inl fun h => .inr (.inl h)) r b n hr i hi (.inr (.inr h))
    · have := hmap r b n hr i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · -- the runtime's memory: the entry's, unmapped, or none of what the callee wrote
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact hrt1.2.2 a h'
    · exact hk0.isNoneRt h'
    · exact absurd h (hno a h')
  · -- the scratch after the call
    rcases hscr with ⟨h1, e23, e21, hl⟩ | ⟨h1, e21, h0, hl, hnb⟩
    · exact .inl ⟨h1, e23, e21, hl⟩
    · refine .inr ⟨h1, e21, h0, hl, ?_⟩
      have hnb2 := (hnb.kept hk1).kept_rt hpost.keep fun i hi => ((hnb.kept hk1).2.2 i hi).2
      refine ⟨hnb2.1, hnb2.2.1, fun i hi => ⟨(hnb2.2.2 i hi).1, fun ho => hno _ (.inr ?_) ho⟩⟩
      rw [hrdx, hrcx, e21]
      exact inRange_add hnb2.2.1 hi
