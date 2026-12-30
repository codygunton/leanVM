module

public import ProverX64V3Clmul.Shim.StartK.HintDrop
public import ProverX64V3Clmul.Shim.StartK.FGKit
public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phases F and G: the drop glues' calls

- `statics_leaf`: the statics after a leaf, as at the entry;
- `RelJtAt.congr`, `rhintJt_at`: `drop_glue::<RHint>`'s jump table, as at the entry;
- `jtObjs`: a frame object and the jump table as a `JtGlueSpec`'s caller objects;
- `ins_dropt`: `insert`'s `None` dropped (`drop_glue::<Option<Vec<RHint>>>`, nothing freed).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-- A relative jump table in memory that agrees on its bytes. -/
theorem RelJtAt.congr [Kraken.Labels] {d d' : DataMem} {jt : Label} {ts : List Label}
    (h : RelJtAt d jt ts)
    (hag : ∀ i < 4 * ts.length, d'.get? ((Kraken.label! jt).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! jt).toBitVec + BitVec.ofNat 64 i)) : RelJtAt d' jt ts := by
  obtain ⟨hm, hnw, hj⟩ := h
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact hm i hi, hnw, fun j hjl ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := hj j hjl
  refine ⟨v, fun i hi ↦ ?_, hv⟩
  simp only [List.length_map, List.length_range] at hi
  rw [ProverAsm.Model.End.Repr.addr_add, hag _ (by omega), ← ProverAsm.Model.End.Repr.addr_add]
  exact hb i (by simpa using hi)

section
variable [Host] {c : SC}

/-- **The statics after a leaf**, its writes in `limOk` ranges. -/
theorem statics_leaf (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d d' : DataMem} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) (hag : StKept c (staticsIn c.m0.dmem) d) {dd : MachineData}
    (hsame : ∀ a, ¬ InLim (A.env g dd ret) lim a → d'.get? a = d.get? a) :
    StKept c (staticsIn c.m0.dmem) d' :=
  sBase_agree_step h hag fun a hne ↦
    .inl (writable_lim h h.got hrs hfx hlim (Classical.byContradiction fun hl ↦ hne (hsame a hl)))

theorem rhintJt_static [Kraken.Labels] : rhintJt ∈ staticRegions := by
  simp [staticRegions, startRo, rhintJt]

/-- **`drop_glue::<RHint>`'s jump table** in memory that keeps the statics. -/
theorem rhintJt_at (h : SHyp c) {d : DataMem} (hag : StKept c (staticsIn c.m0.dmem) d) :
    RelJtAt d ".LJTI12_0" rhintDropJt :=
  RelJtAt.congr h.statics.1.2.2.2.2.2.2.1 fun i hi ↦
    hag.1 _ (List.mem_append_left _ rhintJt_static) i (by simpa [rhintDropJt] using hi)

/-- **A frame object and `drop_glue::<RHint>`'s jump table** as a `JtGlueSpec`'s caller objects:
apart, the runtime's precondition's objects, apart from the GOT slots. -/
theorem jtObjs (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base)
    (hag : StKept c (staticsIn c.m0.dmem) d.dmem) {o n : Nat} (ho : 8 ≤ o) (hn0 : 0 < n)
    (hon : o + n ≤ fsz + 8) :
    RelJtAt d.dmem ".LJTI12_0" rhintDropJt ∧ Apart (c.base + BitVec.ofNat 64 o) n rhintJt.1 rhintJt.2 ∧
      ProverX64V3Clmul.Shim.CallerObjs σ d c.S [(c.base + BitVec.ofNat 64 o, n), rhintJt] ∧
      (∀ q ∈ [(c.base + BitVec.ofNat 64 o, n), rhintJt], GotApart q.1 q.2) := by
  have := h.rsp
  have hbt := SC.base_toNat h
  have hjt := rhintJt_at h hag
  have hjs : rhintJt ∈ staticsIn c.m0.dmem := List.mem_append_left _ rhintJt_static
  have hjf := static_facts h rhintJt_static
  have hnw : NoWrap (c.base + BitVec.ofNat 64 o) n := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine ⟨hjt, Drop.apart_of_off hnw hjf.1 hn0 (show 0 < 64 by decide) fun i hi hin ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩
  · obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hjf.1 hin
    have hs := frame_scratch0 h (i := o + i) (by omega)
    rw [← ProverAsm.Model.End.Repr.addr_add, he] at hs
    exact (static_byte h hjs hj).2.2.1 hs
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact callerObj_frame h hn hk hrsp ho hn0 hon _ (List.mem_singleton_self _)
    · refine ⟨fun i hi ↦ hk.getRt (fun ho ↦ (static_byte h hjs hi).2.1 (.inl ho)) (static_byte h hjs hi).1, hjf.1, fun i hi ↦ ⟨fun hown ↦
        (static_byte h hjs hi).2.1 (hn.2.2.2 _ hown), fun hs ↦ ?_⟩⟩
      exact (static_byte h hjs hi).2.2.1 (scratchRet_stack h hrsp hs)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact gotApart_frame h hn0 hon
    · exact hjf.2.1

/-- **`insert`'s `None` dropped**: nothing freed, the lists' loop's head past the run (`dropt`). -/
theorem ins_dropt (h : SHyp c) (hdrop : OptRHintVecDropSpec c.rt c.S) {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c ins (PIns c) g s) {s1 : MachineState}
    (hm : Match (ins.envAt c.k g s.data) wIns.S0 s1.data)
    (hpc : Stop.Ok (ins.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Isa.IsaRHintOption.entryLabel dropt.i)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c dropt (PDropt c) (gOf σIns0_dropt (ins.envAt c.k g s.data)) s2) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, tail, hR, h60, h83, hlead, hF⟩ := hA.p
  have henv : (ins.envAt c.k g s.data).vars = g := rfl
  have hrs : ins.rs.take 6 = baseRs := rfl
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0⟩ := ckIns0_dropt
  have hw : writesWithin wIns.S0 [(0, 0, 8)] = true := callOk2_ww hok
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  -- `insert`'s result word, `None`.
  have hw83 : fieldOf s.data.dmem (c.base + BitVec.ofNat 64 24) 0 = 2 ^ 64 - 1 := by
    have := frame_word (A := ins) rfl hA (X := 16) (j := 83) (by decide)
    unfold fieldOf
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact this.trans h83
  refine (give_call h hrs rfl rfl hA hF.base hm hpc (B := dropt) rfl hw hlim hrsp0 (sg := σIns0_dropt)
    hok hcv (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := []) (fun _ hb ↦ (List.not_mem_nil hb).elim)
    hF.base.2.1.choose_spec.2.1.1 (fun b hb ↦ ⟨hb, List.not_mem_nil⟩)
    (fun σ ↦ hdrop σ []) (fun σ hn ht hpre hdf hk hrsp hsame ↦ ?_) fun s2 hb2 hkeep hheld ↦ ?_)
  · have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 := leaf_ptr0 rfl hA.fixed hm hrdi0
    have hag1 := statics_leaf h hrs hA.fixed hlim hF.base.2.2.2.2 hsame
    obtain ⟨hjt, hap, hobjs, hgot⟩ := jtObjs h hn hk hrsp hag1 (o := 24) (n := 24) (by decide)
      (by decide) (by decide)
    have hnone : fieldOf s1.data.dmem (reg s1.data .rdi) 0 = 2 ^ 64 - 1 := by
      rw [hrdi, ← hw83]
      unfold fieldOf
      refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        ProverAsm.Model.End.Repr.addr_add]
      exact hsame _ (frame_not_lim h hrs hA.fixed (by decide) (by omega) (by
        intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp only; omega))
    have hfree : optRHintVecFree s1.data.dmem (reg s1.data .rdi) = [] := by
      unfold optRHintVecFree; rw [ite_eq_left hnone]
    have hreads : optRHintVecReads s1.data.dmem (reg s1.data .rdi) = [] := by
      unfold optRHintVecReads; rw [ite_eq_left hnone]
    refine ⟨⟨fun hne ↦ absurd hnone hne, hjt, by rw [hrdi]; exact hap,
      ⟨hpre, hdf, by rw [hrdi]; exact hobjs, by rw [hrdi]; exact hgot, by rw [hfree]; rfl,
        List.nodup_nil, fun _ hb ↦ (List.not_mem_nil hb).elim, fun _ hb ↦ (List.not_mem_nil hb).elim,
        by rw [hreads]; exact fun _ hr ↦ (List.not_mem_nil hr).elim⟩⟩,
      fun m' ⟨⟨σ', hrp, hlive, hdf'⟩, hH⟩ ↦ ⟨hdf', hH, σ', ?_, ?_, ?_, fun _ hb ↦ (List.not_mem_nil hb).elim⟩⟩
    · exact hrp
    · intro b hb; rw [hlive] at hb; exact hb
    · intro b hb _; rw [hlive]; exact hb
  · -- `dropt`'s facts.
    have hlo : lo (gOf σIns0_dropt (ins.envAt c.k g s.data)) = lo g := gOf_lo' (by decide) henv
    have hhdr : AgreeAt s.data.dmem s2.data.dmem c.mapA 48 := mapA_agree fun o h48 ho hout ↦
      hheld _ (held_frame h ho) (frame_not_lim h hrs hA.fixed (by decide) ho hout)
    have hF2 := (hF.frame0 (ctrl_agree hF.base.2.2.2.2 hb2.2.2.2.2 hF.map.2.2)
      (fun b hb i hi ↦ hkeep b (List.mem_append_left _ hb) List.not_mem_nil i hi) hhdr hb2).1
    refine ⟨o, names, prog, m, lists, arms, tail, ?_, ?_, hlead, by rw [hlo]; exact hF2⟩
    · show RecsAt c prog m (BinOp.apply .add .W64 (g 77) (g 61)) tail lists
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hR
    · rw [gOf_some rfl]; exact h60

end

end

end ProverX64V3Clmul.Shim.StartK
