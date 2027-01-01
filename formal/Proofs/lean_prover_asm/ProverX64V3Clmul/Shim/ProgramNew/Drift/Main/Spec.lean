module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Main.Sort
import ProverAsm.Heavy

/-!
# `driftsort_main<(K, Vec<u16>)>`'s contract

`rd_step`: after `drift::sort`, the scratch's block (above 128 entries) `free`d, to `x`. `x_step`:
the return, the slice a permutation of its entries, the live blocks the entry's.

`driftsort_fail`: the ingested code placed on the host meets `DriftsortBcFail` with `S` bytes of
stack, given the contracts of `malloc` and `free` and of `drift::sort` in lazy mode, each with at
most `S - 4176` bytes (its frame and a callee's return slot below the return address). The run
stops only at `handle_error`, with a failed allocation (`SpecOrFail`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Main

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (ult64 eq64)
open ProverX64V3Clmul.Isa.FieldKVec2
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent entBytes)
open ProverX64V3Clmul.Shim.ProgramNew (DriftsortBcFail DriftsortBcPre DriftsortBcPost driftsortBcLabel)

set_option Elab.async false

@[expose] public section

sym_walk wRd := run code (jumpTable code) cuts rd.i rd.S
sym_walk wX := run code (jumpTable code) cuts x.i x.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {xs : List Ent}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **After `drift::sort`**: the block `free`d when there is one, to `x`. -/
theorem rd_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 4176 ≤ S)
    (hpre : Pre rt S σ0 xs m0)
    (hA : At2 k m0 4176 (Out σ0 S m0) Hp rd (PRd rt σ0 m0 xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 4176 (Out σ0 S m0) Hp x (PX rt σ0 m0 xs) g' st' (rtRel σ0.own)) st := by
  have hS : 4176 ≤ S := by omega
  obtain ⟨hdf, h20, ⟨ys, hyp, hv⟩, hh, σ, hrt, hscr⟩ := hA.p
  have hlen : ys.length = xs.length := hyp.length_eq
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRd ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no block
    have hc1 : (g 20).toNat ≤ 128 := by
      have h := hc.1
      have e : (rd.envAt k g st.data).vars 20 = g 20 := rfl
      simp only [SBool.eval, Sym.eval, ult64, eq64, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, e] at h
      rcases h with h | h
      · simp at h; omega
      · simp [h]
    obtain ⟨-, -, -, hl⟩ | ⟨h128, -⟩ := hscr
    · refine .done _ ⟨_, hA.next (B := x) hm hpc (σ := []) (p := 3) (lim := [(0, 0, 4176)])
        (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
          .inr) ⟨(ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf,
          ⟨ys, hyp, v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hlen hv⟩,
          hh.trans (hole_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide)), σ, rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hrt, hl⟩⟩
    · omega
  · -- `free` of the block
    have hc1 : 128 < (g 20).toNat := by
      have h := hc.1
      have e : (rd.envAt k g st.data).vars 20 = g 20 := rfl
      simp only [SBool.eval, Sym.eval, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne, ne_eq, e] at h
      obtain ⟨h1, h2⟩ := h
      simp at h1
      have : (g 20).toNat ≠ 128 := fun x => h2 (BitVec.eq_of_toNat_eq (by simp [x]))
      omega
    obtain ⟨h128, -⟩ | ⟨-, -, h0, hl, hnb⟩ := hscr
    · omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 4176 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (rd.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := rd.envAt k g st.data) (b := g 17) (n := 4184) rfl, base17 hA]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 23 := hm.regs .rdi (.var 23) rfl
    have hrt1 : RtAt rt σ0 m0 σ st1.data :=
      rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hrt
    have hv1 := v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hlen hv
    have hnb1 := hnb.kept hk1
    have hblk : ∀ a, InRange (reg st1.data .rdi) (32 * rN xs.length) a → σ0.own a ∨ Unm m0 a :=
      fun a h => by
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Bus.X64.LayoutOf.StackOffsets.inRange_elim h
        rw [hrdi]; exact (hnb1.2.2 i hi).1
    refine Eventually.mono (At2.call hA hm hpc (hfree σ (32 * rN xs.length))
      ⟨freePre_live (callee_rtPre hpre hSr hrsp hk0 hrt1)
        (by rw [show st1.data.regs.get64 .rdi = g 23 from hrdi, hl]; simp) fun i hi h => ?_, by call_rule (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf⟩ rfl
      (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 4176)]) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange (reg st1.data .rdi) (32 * rN xs.length) a ∨
        (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
    · obtain ⟨hm', ho'⟩ := stack_ok hpre (callee_stack hpre hSr hrsp h).1
      rw [show st1.data.regs.get64 .rdi = g 23 from hrdi] at hm' ho'
      refine (hnb1.2.2 i hi).1.elim ho' fun h => ?_
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm'
      cases hm'
    intro st2 ⟨⟨σ2, hcase⟩, hdf2⟩
    have hrdi0 : reg st1.data .rdi ≠ 0 := by rw [hrdi]; exact h0
    obtain ⟨-, hpost, hl2⟩ := hcase.1.resolve_left fun h => hrdi0 h.1
    refine ⟨CallEff.of_rt_free hpost hk0 hrt1.2.2 (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) hblk
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
        (call_apart hpre hS hSr hA rfl rfl hrt1 hrsp (fun a h => (hblk a h).elim .inl fun h => .inr (.inl h))),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => (h : False).elim),
      hdf2, ⟨ys, hyp, v_call hpre hSr hpost hrt1 hrsp hk0 (fun a hV hb => ?_) hlen hv1⟩,
      (hh.trans (hole_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide))).trans hcase.2, σ2,
      rtAt_post hpost hrt1 hk0 hblk, by rw [hl2, hrdi, hl, List.erase_cons_head]⟩
    obtain ⟨hmv, hov, -⟩ := v_ok hpre hV
    rcases hblk a hb with h | h
    · exact hov h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmv; cases hmv

/-- Where a run of `driftsort_main` ends: its return, the slice a permutation of `xs`, or an
allocation failure. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (xs : List Ent) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    DriftsortBcPost rt S σ0 (xs.map entBytes) m0 st.data) ∨ FailStop st

/-- **The return**: `DriftsortBcPost`. -/
theorem x_step (hp : Placed code k) (hS : 4176 ≤ S) (hpre : Pre rt S σ0 xs m0)
    (hA : At2 k m0 4176 (Out σ0 S m0) Hp x (PX rt σ0 m0 xs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 xs m0) st := by
  obtain ⟨hdf, ⟨ys, hyp, hv⟩, hh, σ, hrt, hl⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hn := pre_n hpre
  have hlen : ys.length = xs.length := hyp.length_eq
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  have hrt' : RtAt rt σ0 m0 σ st'.data :=
    rtAt_leaf hpre hS hA rfl hm (lim := []) (by decide +kernel) (by decide) hrt
  have hv' := v_leaf hpre hS hA rfl hm (lim := []) (by decide +kernel) (by decide) hlen hv
  have hV : ∀ a, InV m0 a ↔ InRange (reg m0 .rdi) (32 * (xs.map entBytes).length) a := fun a => by
    unfold InV; rw [hn, List.length_map]
  refine ⟨e1, e2, σ, ys.map entBytes, (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf,
    ⟨⟨rtPost_saved e3 fun _ h => h, hrt'.1, hrt'.2.1.1, e4.mono fun a h => ?_,
      fun a h => (hrt'.2.2 a h).imp_right .inl, hrt'.2.1.2⟩, fun a h => hrt'.2.2 a h⟩,
    fun b hb => by rw [hl]; exact hb, fun b hb => by rw [hl] at hb; exact hb,
    hyp.map entBytes, Drift.ents_bytes ys _ hv',
    hh.trans (hole_leaf hpre hS hA rfl hm (lim := []) (by decide +kernel) (by decide))⟩
  rcases h with h | h | h | h
  · rw [List.append_nil] at h
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hq' : q = (0, 0, 4176) := List.mem_singleton.mp hq
    subst hq'
    have hb' : (b, sz) = (g 17, 4184) := Option.some.inj (hb.symm.trans rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    refine .inr (.inl ?_)
    unfold scratch
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    simp only at h1 h2
    omega
  · exact (h : False).elim
  · rcases out_cases hpre h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((hV a).mp h)))
  · exact .inr (.inr (.inr h))

/-- **`driftsort_main<(K, Vec<u16>)>` meets its contract**, with the contracts of `malloc` and
`free` for `Sm` bytes of stack and of `drift::sort` in lazy mode for `Sd`, each at most `S - 4176`. -/
theorem driftsort_fail (hp : Placed code k) {Sm Sd : Nat} (hmal : MallocSpec rt Sm)
    (hfree : FreeSpec rt Sm) (hSm : Sm + 4176 ≤ S) (hdrift : Drift.DriftSpec rt Sd false)
    (hSd : Sd + 4176 ≤ S) : DriftsortBcFail rt S := by
  intro σ0 es m0 hpre0
  obtain ⟨hrt, hdf, hn, hpos, h14, hl32, hby, hobj, hgot, hend⟩ := hpre0
  obtain ⟨xs, hxs, hv⟩ := Drift.bytes_ents es (reg m0 .rdi) hl32 hby
  subst hxs
  have hpre : Pre rt S σ0 xs m0 := by
    simp only [List.length_map] at hn hpos h14 hobj hgot hend
    exact ⟨hrt, hdf, hn, hpos, h14, hv, hobj, hgot, hend⟩
  have hS : 4176 ≤ S := by omega
  have hl : Kraken.label! driftsortBcLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have fromDs : ∀ {g st}, At2 k m0 4176 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Done rt S σ0 xs m0) st := fun hA =>
    Eventually.bind (ds_step hp hdrift hSd hpre hA) fun _ ⟨_, hA⟩ =>
      Eventually.bind (rd_step hp hfree hSm hpre hA) fun _ ⟨_, hA⟩ => x_step hp hS hpre hA
  refine Eventually.bind (entry_step hp hS hpre) fun _ h => ?_
  rcases h with ⟨_, hA⟩ | ⟨_, hA⟩
  · exact fromDs hA
  · refine Eventually.bind (ma_step hp hmal hSm hpre hA) fun _ ⟨_, hA⟩ => ?_
    exact Eventually.bind (pm_step hp hS hpre hA) fun _ h => h.elim (fun ⟨_, hA⟩ => fromDs hA)
      fun h => .done _ (.inr h)

end

end

#guard_axioms driftsort_fail

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Main
