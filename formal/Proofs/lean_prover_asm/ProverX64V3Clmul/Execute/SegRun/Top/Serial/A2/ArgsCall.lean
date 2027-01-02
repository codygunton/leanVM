module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.OkRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cmp
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabDef
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): `Prediction::args(k)`'s call

`f2_walk`: from 1363 to 1372 with the table of iteration `k`'s arguments at `R + 1024` and its words in the ghosts
253 to 255, or a stop of the call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Prediction Arg predArgs foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun (seedMap)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec ArgsPost argsFrame cellTableBlock)

@[expose] public section

/-- **The table of iteration `k`'s arguments**, its control bytes, mask and items in the ghosts 253 to 255. -/
def ArgT [Host] (p : Prediction Arg) (k : Nat) (nb : List Region) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ (ctrl : BitVec 64) (T : RawTable Nat Cell), TabD ctrl T nb d ∧ T.Rep foldHash (seedMap (predArgs p k)) ∧
    g 253 = ctrl ∧ g 254 = BitVec.ofNat 64 T.mask ∧ g 255 = BitVec.ofNat 64 T.fullList.length

end

public section

variable [Host] {X : Px a2Fx} {g : Nat → BitVec 64} {st : MachineState} {hc hd ha : VecHdr} {p : Prediction Arg}
  {k : Nat} {R : MachineState → Prop} {nb : List Region}

omit [Host] in
/-- The registers at the call. -/
theorem f2_regs : wF2.S0.reg .rdi = some (.ptr 0 1032) ∧ wF2.S0.reg .rsi = some (.ptr 0 336) ∧
    wF2.S0.reg .rdx = some (.var 220) := by
  decide +kernel

omit [Host] in
/-- The leaf writes the return address only. -/
theorem f2_tight : writesWithin wF2.S0 [(0, 0, 8)] = true := by
  decide +kernel

omit [Host] in
/-- a2's words are the templates'. -/
theorem predW_f2 : predW ⊆ f2.words := by
  decide +kernel

/-- A byte of the result is one the callee may write. -/
theorem res_lim {σ : RtState} {lv : List Region} {d : DataMem} {E : Env} (h : Sofar X.c σ lv X.tb d)
    (h0 : E.regions[0]? = some (X.c.R - 8#64, 2456)) {q : BitVec 64} (hq : InRange (X.c.R + 1024#64) 32 q) :
    InLim E [(0, 1032, 1080)] q := by
  obtain ⟨-, hR8, hRn, h1, h2⟩ := h.toNats
  unfold NoWrap at h2
  have e : (X.c.R + 1024#64).toNat = X.c.R.toNat + 1024 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hfn := segRunFrame_eq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  exact ⟨_, List.mem_singleton_self _, _, _, h0, by dsimp only; omega, by dsimp only; omega⟩

/-- **The call** (1363 to 1368). -/
theorem f2_call (hX : X.Ok) (hargs : Args.ArgsSpec X.c.rt (X.c.S + walkFrame - argsFrame)) (P : PredL X hc hd ha p)
    (hk : X.g0 220 = BitVec.ofNat 64 k) (hk2 : 2 ≤ k) (hk64 : k < 2 ^ 64) (hnd : (p.args.map (·.1)).Nodup)
    (hfit : ∀ a ∈ p.args, (p.start k).fp + a.1 < 2 ^ 32) (hA : X.At f2 [] (fun _ _ ↦ True) g st)
    (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60) (hR : ∀ st', AllocAbort st' → R st')
    (kT : ∀ nb g' st', X.At ta0 nb (ArgT p k nb) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_F2 1368
  have hS' : X.c.S + walkFrame - argsFrame + argsFrame = X.c.S + walkFrame :=
    Nat.sub_add_cancel (Nat.le_trans (by decide : argsFrame ≤ walkFrame) (Nat.le_add_left _ _))
  refine At2.walkRetB hX.placed hA free_F2 wF2 1368 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hg := hA.p.1.base hX
  have h0 : ((f2.withRet 1368).envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) :=
    (base_get (B := f2.withRet 1368) (ws := []) hg rfl (by decide)).trans rfl
  have hb0 : ((f2.withRet 1368).envAt X.c.k g st.data).base 0 = X.c.R - 8#64 := Env.base_eq (n := 2456) h0
  -- the registers
  have hrdi : reg st1.data .rdi = X.c.R + 1024#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ f2_regs.1]
    show ((f2.withRet 1368).envAt X.c.k g st.data).base 0 + BitVec.ofInt 64 1032 = _
    rw [hb0]
    exact Merge.frame_add X.c 1024
  have hrsi : reg st1.data .rsi = X.c.R + 328#64 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ f2_regs.2.1]
    show ((f2.withRet 1368).envAt X.c.k g st.data).base 0 + BitVec.ofInt 64 336 = _
    rw [hb0]
    exact Merge.frame_add X.c 328
  have hrdx : (reg st1.data .rdx).toNat = k := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ f2_regs.2.2]
    show (g 220).toNat = _
    rw [hA.p.1 220 rfl, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  -- the prediction, in the call's memory
  have hf : SegWalk.AgreeAt X.d0 st1.data.dmem (X.c.R + 328#64) 96 := fun u hu ↦ by
    rw [← P.frame hX hA (ws0 := []) rfl predW_f2 u hu]
    refine hm.sameOutside_within hA'.wf f2_tight _ ?_
    rw [BitVec.add_assoc, show (328#64 + BitVec.ofNat 64 u : BitVec 64) = BitVec.ofNat 64 (328 + u) from
      (BitVec.ofNat_add 328 u).symm, ← Merge.frame_add X.c (328 + u)]
    exact not_inLim hA'.wf h0 (lo := 8) (hi := 2456) (by decide) (by decide) (by omega) (by omega)
  refine (Px.call (B := ta0) hX hA' (Q' := ArgT p k) (Stp := AllocAbort)
    (Qc := fun σ m2 ↦ ArgsPost X.c.rt (X.c.S + walkFrame - argsFrame) σ p st1.data m2) (ws0 := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm
    ok_F2_1368.2.2 hpc free_nil (by decide) ok_F2_1368.1 ok_F2_1368.2.1 (by decide) (by decide)
    (fun σ hS hrsp hdf ↦ hargs σ p hc hd ha st1.data
      (P.argsPre hX hS hf hS' hdf hrsp hrdi hrsi hrdx hk2 hnd hfit hcu)) fun σ m2 hS hpost ↦ ?_).bind
    fun st2 h ↦ h.elim (fun ⟨nb, h⟩ ↦ ?_) fun h ↦ .done _ (hR st2 h)
  · obtain ⟨σ', ctrl, T, hpost, hdf', hhole, hgift, hseed, hblk⟩ := hpost
    rw [hS', hrdi] at hpost
    rw [hrdi, hrdx] at hseed
    rw [hS'] at hblk
    obtain ⟨mb, hmb, hlive, hnb, hnd'⟩ : ∃ mb : List Region,
        ((T.mask = 0 ∧ ctrl = addrOf Args.emptyGroupLabel ∧ mb = []) ∨ (3 ≤ T.mask ∧ mb = [tabBlk 40 ctrl T.mask])) ∧
        σ'.live.Perm (mb ++ σ.live) ∧
        (∀ b ∈ mb, Handed (X.c.S + walkFrame) σ σ' (fun _ ↦ False) st1.data m2 b.1 b.2) ∧ mb.Nodup := by
      rcases hblk with ⟨h1, -, h3, hl⟩ | ⟨h3, hl, hh⟩
      · exact ⟨[], .inl ⟨h1, h3, rfl⟩, hl, fun b hb ↦ absurd hb List.not_mem_nil, List.nodup_nil⟩
      · refine ⟨[cellTableBlock ctrl T.mask], .inr ⟨h3, rfl⟩, hl, fun b hb ↦ ?_, List.nodup_singleton _⟩
        rw [List.mem_singleton] at hb
        subst hb
        exact hh
    obtain ⟨hD, hit⟩ := TabD.of hseed hmb
    -- the table's words
    have hmw : ∀ (o v : Nat), WordAt m2.dmem (X.c.R + 1024#64 + BitVec.ofNat 64 o) 8 v →
        word m2.dmem (((f2.withRet 1368).envAt X.c.k g st.data).base 0 + BitVec.ofNat 64 (1024 + o + 8)) =
          BitVec.ofNat 64 v := fun o v hv ↦ by
      rw [hb0, Merge.frame_add X.c (1024 + o), BitVec.ofNat_add, ← BitVec.add_assoc]
      exact ProverAsm.Runtime.word_of_wordAt hv
    refine ⟨σ', mb, _, hpost, fun q hq ↦ res_lim hS.sofar h0 hq, hgift, hhole, hnd', hnb,
      fun x ↦ by rw [hlive.mem_iff, List.mem_append], hdf', fun _ _ ↦
        ⟨ctrl, T, hD, hseed.2, ?_, hmw 8 _ hseed.1.mask, hmw 24 _ hit⟩⟩
    refine (hmw 0 ctrl.toNat (by simpa using hseed.1.ptr)).trans ?_
    simp
  · rw [List.append_nil] at h
    exact kT nb _ st2 h

/-- **The table's first group's window** (1368 to 1372), `k + 1` stored. -/
theorem ta0_walk (hX : X.Ok) (hA : X.At ta0 nb (ArgT p k nb) g st)
    (kT : ∀ g' st', X.At ta nb (ArgT p k nb) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, ctrl, T, hD, hrep, h253, h254, h255⟩ := hA.p
  refine At2.walkB hX.placed hA wTa0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hw := edgeOk2_writes ok_Ta0.1
  have hq : ∀ σ', Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ' st'.data.dmem → TabD ctrl T nb st'.data.dmem :=
    fun σ' hS' ↦ hD.keep hX hS hS' fun y hy q hq ↦ Px.leaf_keep hX hA (ws0 := []) rfl hm hw (by decide) hy hq
  have hb13 : (ta.envAt X.c.k (gOf [] (ta0.envAt X.c.k g st.data)) st'.data).base 13 = ctrl := by
    refine (Env.base_eq (n := 16) (show (ta.regions _)[13]? = _ from rfl)).trans h253
  refine kT _ st' (Px.next (B := ta) (ws := [(253, 16)]) (ro := [13]) (bd := [alignFactAt 13 0 16]) (ws0 := []) hX hA rfl
    rfl rfl (by decide) rfl hm hpc free_nil ok_Ta0.1 ok_Ta0.2 (by decide) (fun q hq ↦ .inl hq) (fun σ' hS' _ ↦
      ⟨Wins.ro (fun w hw ↦ ?_)
        (fun i hi ↦ (by decide : ∀ i < 1, 13 + i ∈ ta.ro) i (by simpa using hi)), fun q hq' ↦ ?_, fun q hq' ↦ .inr ?_⟩)
    fun σ' hS' _ _ ↦ ⟨ctrl, T, hq σ' hS', hrep, h253, h254, h255⟩)
  · obtain rfl := List.mem_singleton.mp hw
    have h := (hq σ' hS').winGroup hX hS' (G := 0) (.inl rfl)
    rw [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl] at h
    show Win X.c st'.data.dmem (g 253) 16
    rw [h253]
    exact h
  · obtain rfl := List.mem_singleton.mp hq'
    show g 253 = _ + BitVec.ofInt 64 0
    rw [hb13, h253]
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.mp hq'
    exact ProverX64V3Clmul.Execute.ExecOnce.MemDrop.align16 (by rw [hb13]; exact hD.align)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
