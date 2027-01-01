module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Prior
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Model
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `place_value`

At `6391` (`PriorAt n`, RDX `n`), the handler calls `place_value(464(%rsp), pw, n, 752(%rsp), pb)`
(`pvCallOk`, `SegWalk.PlaceValueSpec`): the result's `Vec<[u64; 2]>` of the placed words and the
fills at `464(%rsp)`, its block `pv` handed out. The call reads the prior words (a temporary block),
the lanes (the frame) and `place_value`'s pools, which the loop's read-only data holds
(`Held.wconsts`, `roData`: `WalkMem.keccakRoLabels`); it stops only at a failed allocation
(`SpecOrAbort`). At `6396` (`pvRetOk`) its capacity
and pointer go to `968(%rsp)` and `720(%rsp)`, the fills to `2176(%rsp)`, the cells' block to
`48(%rsp)`, and the put loop starts at `6411` (`PutAt 0`): `pv_run`.

- `On.of_callOut`, `Step.of_callOut`: a call that writes a frame range and hands out blocks, from
  the loop, the state exact (`On.of_swap`; `On.of_alloc`'s for a frame result).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (leaf_word walkOk_spec)
open ProverX64V3Clmul.Execute.SegWalk (PlaceValueSpec LimbsAt placedBytes)
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept)
open ProverAsm.Model.Execute (maxCells maxSteps placeValue placeFillsOf)
open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters (K)
open ProverAsm.Model.Trace (readCountsN)

@[expose] public section

/-! ## A call that writes a frame range and hands out blocks -/

/-- **A frame's gift moved to its writes**, its bytes none of the runtime's after and still mapped. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Frame.giftAll [Kraken.Labels] {rt : Runtime}
    {σ σ' : RtState} {W G : BitVec 64 → Prop} {m m' : MachineData}
    (h : Frame rt σ σ' W G m m') (hk : KeptOff σ.own m.dmem m'.dmem) (hno : ∀ p, G p → ¬ σ'.own p) :
    Frame rt σ σ' (fun p ↦ W p ∨ G p) (fun _ ↦ False) m m' := by
  obtain ⟨-, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun p hp ↦ hk p fun h ↦ hp (.inl h), hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hp (hno p h)

variable [Host] {c : Ctx} {s : LS}

/-- The frame of a call from the loop that writes `out`, its writes the spills, the callee's
stack and `out`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.callOut_frame {L : Nat} {m m1 m' : MachineData}
    (h : On c s L m) (hsl : SpillLeaf c s m m1) {σ' : RtState} {out : BitVec 64} {n : Nat}
    (hrp : RtPost c.rt c.S s.σ σ' (InRange out n) m1 m') (hno : NotOwned σ' [(out, n)]) :
    ∃ W' : BitVec 64 → Prop, (∀ p, W' p → OpScratch c s p) ∧
      Frame c.rt s.σ σ' (fun p ↦ (W' p ∨ scratch m1 c.S p) ∨ InRange out n p) (fun _ ↦ False)
        m m' := by
  obtain ⟨W', F1, hW'⟩ := h.spill_frame (ProverX64V3Clmul.KeccakGkr.Frame.refl
    (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  exact ⟨W', hW', ((F1.trans (Frame.of_post hrp)).mono (fun _ hp ↦ hp)
    fun p hp ↦ hp.elim False.elim id).giftAll (fun p ho hp ↦ hrp.1.2 p (fun h ↦ ho (h.resolve_right id)) (hsl.1 p hp))
    fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩⟩

/-- **A call from the loop that writes the frame range `out` and hands out `E`, the state exact**
(`On.of_swap`): from the loop's state `s` at `m`, the handler's spills to the call `m1` (RSP
`R - 8`), the callee returns (RSP `R`): the loop holds `s` with the callee's runtime state, the
handler's locals kept. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.of_callOut {L : Nat} {m m1 m' : MachineData}
    (h : On c s L m) (hsl : SpillLeaf c s m m1)
    (hrsp : rspOf m1 = c.R - 8#64) {σ' : RtState} {out : BitVec 64} {n : Nat}
    (hout : ∀ p, InRange out n p → OpScratch c s p)
    (hrp : RtPost c.rt c.S s.σ σ' (InRange out n) m1 m') (hno : NotOwned σ' [(out, n)])
    {E : List Region} (hls : LiveSwap s.σ σ' [] E)
    (hhand : ∀ b ∈ E, Handed c.S s.σ σ' (fun _ ↦ False) m1 m' b.1 b.2) (hdf : m'.df = false)
    (hrsp' : rspOf m' = c.R) :
    On c { s with σ := σ' } L m' ∧ KeepsLocals c false m m' := by
  obtain ⟨W', hW', F⟩ := h.callOut_frame hsl hrp hno
  have hnil : ∀ {r : Region}, r ∉ ([] : List Region) := fun hr ↦ absurd hr List.not_mem_nil
  exact h.of_swap (X := fun _ ↦ False) (Ob := []) (N := []) (KB := s.blocks)
    (T := []) (E := E) (es' := s.es) (ks' := s.ks) (rh' := s.rh) (hk' := s.hk)
    (F.mono (fun _ hp ↦ hp) fun _ hp ↦ hp.elim)
    (fun p hp ↦ by
      rcases hp with (hp | hp) | hp
      · exact .inr (.inl (hW' p hp))
      · exact .inl (scratch_callee' hrsp hp)
      · exact .inr (.inl (hout p hp)))
    (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun p hp ↦ (hp.elim id fun ⟨_, hr, _⟩ ↦ hnil hr).elim)
    (fun ag _ ↦ h.held.objs_of_agree fun p hp ↦ ag p hp id fun ⟨_, hr, _⟩ ↦ hnil hr)
    hrsp' hdf (by rw [List.nil_append]) (by rw [List.nil_append]; exact List.Perm.refl _) hls
    (fun _ hr ↦ absurd hr hnil) (fun _ hr ↦ absurd hr hnil) List.Pairwise.nil
    (fun _ hr ↦ absurd hr hnil) tempOff_nil (fun _ hr ↦ absurd hr hnil)
    (fun b hb i hi ↦ by
      rcases ((hhand b hb).2.2 i hi).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (isNone_of_kept hsl.1 h1))
      · exact h1.elim)
    ⟨h.held.rowsForm, h.held.vecsForm⟩

/-- **The call's step**: from the loop's state `s` at `m` to the call's return, a `Step` handing out
`E`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Step.of_callOut {L : Nat} {m m1 m' : MachineData}
    (h : On c s L m) (hsl : SpillLeaf c s m m1) (hrsp : rspOf m1 = c.R - 8#64) {σ' : RtState}
    {out : BitVec 64} {n : Nat} (hout : ∀ p, InRange out n p → OpScratch c s p)
    (hrp : RtPost c.rt c.S s.σ σ' (InRange out n) m1 m') (hno : NotOwned σ' [(out, n)])
    {E : List Region} (hls : LiveSwap s.σ σ' [] E)
    (hhand : ∀ b ∈ E, Handed c.S s.σ σ' (fun _ ↦ False) m1 m' b.1 b.2) :
    Step c s { s with σ := σ' } E m m' := by
  have H := h.held
  obtain ⟨W', hW', F⟩ := h.callOut_frame hsl hrp hno
  have hE : ∀ b, b ∈ σ'.live ↔ b ∈ s.σ.live ∨ b ∈ E := fun b ↦ (hls b).trans (by simp)
  have htn : Hints.tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨F.mono (fun p hp ↦ ?_) (fun _ hp ↦ hp.elim), fun b ↦ ?_,
    fun b hb ↦ ?_, fun _ ↦ rfl, ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ ⟨h, rfl⟩,
    fun b _ (hb : b ∈ Hints.tableNew s.tb s.tb) ↦ by
      rw [htn] at hb; exact absurd hb List.not_mem_nil⟩
  · rcases hp with (hp | hp) | hp
    · exact .inl ⟨_, List.mem_cons_self, (hW' p hp).1⟩
    · exact .inr (.inr (scratch_callee' hrsp hp))
    · exact .inl ⟨_, List.mem_cons_self, (hout p hp).1⟩
  · simp only [htn, List.append_nil, List.mem_append]
    rw [hE b]
    constructor
    · rintro (hl | hb)
      · by_cases hbs : b ∈ s.blocks
        · exact .inr (.inl hbs)
        · exact .inl ⟨hl, hbs⟩
      · exact .inr (.inr hb)
    · rintro (⟨hl, -⟩ | hb | hb)
      · exact .inl hl
      · exact .inl (H.live b hb).1
      · exact .inr hb
  · simp only [htn, List.append_nil, List.mem_append] at hb
    rcases hb with hb | hb
    · exact .inl hb
    · obtain ⟨hmap, hnw, hby⟩ := hhand b hb
      refine .inr ⟨hmap, hnw, fun i hi ↦ ?_⟩
      have hf : s.σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
        rcases (hby i hi).1 with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (isNone_of_kept hsl.1 h1)
        · exact h1.elim
      refine ⟨hf.elim .inl (fun h1 ↦ .inr (.inl h1)), (hby i hi).2.1, fun hsc ↦ ?_⟩
      have hm : (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := by
        have hmS := h.rt.1.2.2
        have hsc' := hsc
        unfold scratchRet at hsc'
        obtain ⟨j, hj, e⟩ := inRange_byte hsc'
        rw [e]
        exact hmS j (by omega)
      exact hf.elim (h.rt.2.2.2.1 _ hsc) (ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm)

/-- **What a call from the loop that writes `out` keeps**: mapped memory but the runtime's, and the frame above `R`
off `out`, as at the call. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.callOut_keep {L : Nat} {m m1 m' : MachineData}
    (h : On c s L m) (hsl : SpillLeaf c s m m1) (hce : CallEntry c m1) {σ' : RtState}
    {out : BitVec 64} {n : Nat} (hrp : RtPost c.rt c.S s.σ σ' (InRange out n) m1 m') :
    KeptOff s.σ.own m.dmem m'.dmem ∧
      ∀ p, InRange c.R walkFrame p → ¬ InRange out n p → m'.dmem.get? p = m1.dmem.get? p := by
  have H := h.held
  obtain ⟨W1, F1, -⟩ := h.spill_frame
    (ProverX64V3Clmul.KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt)
    (fun _ h ↦ h.elim) hsl
  have F2 := Frame.of_post hrp
  refine ⟨fun p ho hp ↦ hrp.1.2 p (fun h ↦ ho (h.resolve_right id)) (F1.kept_at hp ho id), fun p hp hno ↦ ?_⟩
  obtain ⟨hf, hnS⟩ := h.above_R hp
  obtain ⟨hm, ho⟩ := H.frame_mapped hf
  exact F2.get_eq ho (fun hw ↦ hnS (scratch_callee' hce.1 hw)) hno (F1.kept_at hm ho id)

/-! ## The put loop's state -/

variable {k : Nat} {L : Nat}

/-- **At the put loop's head** (6411), cell `i` of `n` next: the run holding the cells' block `cb`,
the prior words' `pw` and `place_value`'s `pv` (`16 cap` bytes); the run, the hints, the rows and the
lanes as at 5750 (`sP`); the first `i` placed words put and counted (`placedWrite`) and the counts'
bound; `keepOffsQ` kept from `md`; the cells in `cb`, the words `ws` in `pv`; `n` at `424(%rsp)`,
`pw` at `448(%rsp)`, `4` at `744(%rsp)`, `cb` at `48(%rsp)`, `pv` at `720(%rsp)`, `cap` at
`968(%rsp)`, the fills at `2176(%rsp)`; RBP `cb`, RBX `pv + 16 i`, R12 `4 i`, R13 `4 n`, RCX
`16 (n - i)`; the first `i` cells' counts (from `sP`'s, `readCountsN`) at `2276 + 4 t`, zeros past
them; the counts after the first `i` bumps (`bumps`). -/
structure PutAt (c : Ctx) (s0 : LS) (L : Nat) (m0 md : MachineData) (sP : LS)
    (base n : Nat) (ws : List (K × K)) (fills : Vector UInt64 4) (i : Nat) (cb pw pv : BitVec 64)
    (cap : Nat) (s : LS) (m : MachineData) : Prop where
  run : PRun c s0 L m0 [(cb, 16), (pw, 16 * n), (pv, 16 * cap)] s m
  same : s.r = sP.r ∧ s.ks = sP.ks ∧ s.es = sP.es ∧ s.rh = sP.rh ∧ s.hk = sP.hk
  mem : E5.placedWrite base ws sP.mem i = .ok s.mem
  cnt : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s0.r.steps + 17 + i
  steps : s0.r.steps < maxSteps
  keep : KeepsQ c md m
  le : i ≤ n ∧ 2 ≤ n ∧ n ≤ 3 ∧ n ≤ cap
  hb : base + n ≤ maxCells
  wlen : ws.length = n
  cells : ∀ i' < n, WordAt m.dmem (cb + BitVec.ofNat 64 (4 * i')) 4 (base + i')
  words : LimbsAt m.dmem pv ws
  w424 : WordAt m.dmem (c.slot 424) 8 n
  w448 : WordAt m.dmem (c.slot 448) 8 pw.toNat
  w744 : WordAt m.dmem (c.slot 744) 8 4
  w48 : WordAt m.dmem (c.slot 48) 8 cb.toNat
  w720 : WordAt m.dmem (c.slot 720) 8 pv.toNat
  w968 : WordAt m.dmem (c.slot 968) 8 cap
  fills : ∀ t (ht : t < 4), WordAt m.dmem (c.slot (2176 + 8 * t)) 8 fills[t].toNat
  rbp : reg m .rbp = cb
  rbx : reg m .rbx = pv + BitVec.ofNat 64 (16 * i)
  r12 : reg m .r12 = BitVec.ofNat 64 (4 * i)
  r13 : reg m .r13 = BitVec.ofNat 64 (4 * n)
  rcx : reg m .rcx = BitVec.ofNat 64 (16 * (n - i))
  cw : ∀ t < 3, WordAt m.dmem (c.slot (2276 + 4 * t)) 4
    ((readCountsN ((List.range i).map (base + ·)) sP.mem.cnt).getD t 0)
  mcnt : s.mem.cnt = bumps ((List.range i).map (base + ·)) sP.mem.cnt


omit [Host] in
/-- The words the placed write keeps miss `place_value`'s result `464(%rsp)`. -/
theorem keepOffs_off464 : ∀ w ∈ keepOffs, w.1 + w.2 ≤ 464 ∨ 464 + placedBytes ≤ w.1 := by
  decide

omit [Host] in
/-- `6391`'s and `6396`'s writes miss the fixed slots. -/
theorem pvLim_ok : [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦
    [(0, 56, 64), (0, 728, 736), (0, 976, 984), (0, 2184, 2216)].all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true := by decide

omit [Host] in
theorem pvLim_keep : keepOffs.all (fun w ↦
    [(0, 56, 64), (0, 728, 736), (0, 976, 984), (0, 2184, 2216)].all fun q ↦
      decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by decide +kernel

omit [Host] in
/-- `len << 4` of a small length. -/
theorem shl4_eval [Kraken.Labels] {env : Env} {o len : Nat}
    (h : env.load 0 o 8 = BitVec.ofNat 64 len) (_hl : len < 2 ^ 32) :
    (Sym.bin .shl .W64 (.load 0 o 8) (.lit 4)).eval env = BitVec.ofNat 64 (16 * len) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W64 (env.load 0 o 8) (BitVec.ofNat 64 4)).toNat = _
  rw [h]
  simp [BinOp.apply, shiftCount, shiftMask, low, ext, Width.bits, Nat.shiftLeft_eq]
  omega

/-- **At the call of `place_value`** (6395): the memory `d` of the prior words' end, RSI their block. -/
def PvAt (k : Nat) (pw : BitVec 64) (d : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 6395) ∧ st.data.dmem = d ∧ reg st.data .rsi = pw

/-- **`place_value`** (6391, over its call at 6395, to the put loop's head 6411): from `PriorAt n` (RDX `n`), the output's
lanes `ys` at `752(%rsp)` at 5750 (`md`), the placed byte `pb = 2 x`, the counts' bound at 5750's
`Mem`: `PutAt 0` with the words `placeValue` gives and its fills, or a stop. -/
theorem pv_run (hpl : Placed ExecuteMem.code k) (hpv : PlaceValueSpec c.rt c.S) {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData} {sP : LS} {base n pb : Nat}
    {cb pw : BitVec 64} {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 6391))
    (P : PriorAt c s0 L m0 md sP base n pb n cb pw s st.data)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 n) {ys : KeccakState}
    (hys : ∀ l (hl : l < 25), WordAt md.dmem (c.slot (752 + 8 * l)) 8 (ys[l]'hl).toNat)
    {x : Fin 8} (hpbx : pb = 2 * x.val) (hnx : n = LeanVM.Semantics.placedCells x)
    (hbound : sP.mem.CountsLe ∧ sP.mem.counts ≤ 30 * s0.r.steps + 17 ∧ s0.r.steps < maxSteps)
    (hz : ∀ t < 3, WordAt md.dmem (c.slot (2276 + 4 * t)) 4 0)
    {R : MachineState → Prop} {F : Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS) (pv : BitVec 64) (cap : Nat),
      st'.pc = Host.addrOf (k + 6411) →
      PutAt c s0 L m0 md sP base n (placeValue (E5.priorWords sP.mem base n) ys x)
        (placeFillsOf (E5.priorWords sP.mem base n) (2 * x.val)) 0 cb pw pv cap s' st'.data →
      Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop F st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun b ↦ PvAt k pw st.data.dmem b ∧ Eventually (step1 Host.exe) R b) st := by
  have hr := P.run
  have hon := hr.on
  have hnw := hon.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hpB : placedBytes = 56 := rfl
  have hn4 : n < 4 := by have := P.le; omega
  set prior := E5.priorWords sP.mem base n with hprior
  set ws := placeValue prior ys x with hws
  have hplen : prior.length = n := by simp [hprior, E5.priorWords]
  have hwlen : ws.length = n := by simp [hws, placeValue, hplen]
  have hcbm : (cb, 16) ∈ [(cb, 16), (pw, 16 * n)] := List.mem_cons_self
  have hpwm : (pw, 16 * n) ∈ [(cb, 16), (pw, 16 * n)] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  -- 6391: `place_value`'s call.
  set ret := (Host.addrOf (k + 6396)).toBitVec with hret
  set env := c.env st.data [] [] ret with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env E5.Pre.sNone st.data := hon.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨Sc, hwc, hmc, hsic, hokc⟩ := pv_cut
  obtain ⟨lv, hw, hok⟩ := walkOk_spec hokc
  have hokL : ∀ lf ∈ lv, pvCallOk lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  refine walk_then hpl hwc hwf ⟨trivial, trivial⟩ hpc hm ⟨fun b ⟨hmb, _, hpcb⟩ ↦ .done _ ⟨⟨hpcb, hmb.dmem_eq_ro hwf hmc, ?_⟩, ?_⟩, trivial⟩
  · refine (hmb.regs .rsi _ hsic).trans ?_
    rw [show (Sym.load 0 456 8).eval env = _ from slot_load (o := 448) P.w448,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpcb hmb fun lf hlf st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [pvCallOk, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1.1.1.1.1]; rfl
  have h := hokL lf hlf
  simp only [pvCallOk, Bool.and_eq_true, isStop, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hww1⟩, hrsp1⟩, hrdi1⟩, hrsi1⟩, hrcx1⟩, hrdx1⟩, hr81⟩, hr131⟩, hrbp1⟩ := h
  rw [hs1] at hpc1
  obtain ⟨hsl, hce⟩ := hon.spillLeaf_of_match hwf hm1 hrsp1 hww1 (by decide)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm1.df.trans hon.df)
  set xm : MachineData := { st1.data with regs := st.data.regs } with hxm
  obtain ⟨-, keep1, hblk1⟩ := hr.slotLeaf h0 hwf hm1 (x := xm) rfl hon.rsp rfl hww1
    (by decide) (by decide) (by decide)
  have hsl' := hsl
  obtain ⟨hk1, W1, hs1', hW1⟩ := hsl'
  have P1 := hon.memCallPre hce.1 hce.2 hk1 hs1' fun p hp ↦ ⟨.inl (hW1 p hp).1, (hW1 p hp).2.1⟩
  have hrdi : reg st1.data .rdi = c.slot 464 :=
    (hm1.regs .rdi _ hrdi1).trans ((eval_ptr hb0 (464 + 8)).trans (WalkMem.slot_eq c 464))
  have hrcx : reg st1.data .rcx = c.slot 752 :=
    (hm1.regs .rcx _ hrcx1).trans ((eval_ptr hb0 (752 + 8)).trans (WalkMem.slot_eq c 752))
  have hrsi : reg st1.data .rsi = pw := by
    refine (hm1.regs .rsi _ hrsi1).trans ?_
    rw [show (Sym.load 0 456 8).eval env = _ from slot_load (o := 448) P.w448,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdxN : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1]
    show (reg st.data .rdx).toNat = n
    rw [hrdx]; exact E1.toNat_ofNat_lt (by omega)
  have hr8N : (reg st1.data .r8).toNat = 2 * x.val := by
    rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ hr81]
    show (reg st.data .r8).toNat = _
    rw [P.r8, ← hpbx]; exact E1.toNat_ofNat_lt (by have := x.isLt; omega)
  -- The prior words in `pw`, the lanes at `752(%rsp)`.
  have hlimbs : LimbsAt st1.data.dmem (reg st1.data .rsi) prior := by
    rw [hrsi]
    intro i hi
    rw [hplen] at hi
    have hp := P.prior i hi
    have hk : ∀ {o v : Nat}, o + 8 ≤ 16 * n → WordAt st.data.dmem (pw + BitVec.ofNat 64 o) 8 v →
        WordAt st1.data.dmem (pw + BitVec.ofNat 64 o) 8 v := fun ho hw' ↦
      wordAt_keep hw' fun p hp' ↦ hblk1 _ hpwm p
        (inRange_sub (hr.nowrap _ hpwm) (N := 16 * n) (o := _) (n := 8) ho (by decide) hp').1
    simp only [hprior, E5.priorWords, List.getElem_map, List.getElem_range]
    exact ⟨hk (by omega) hp.1, hk (by omega) hp.2⟩
  have hkeep1 : KeepsP c md st1.data :=
    P.keep.trans (KeepsP.of_lim (m' := xm) keep1 (by decide +kernel))
  have hlanes : ∀ l (hl : l < 25),
      WordAt st1.data.dmem (reg st1.data .rcx + BitVec.ofNat 64 (8 * l)) 8 (ys[l]'hl).toNat :=
    fun l hl ↦ by
      rw [hrcx, E5.Pre.slot_off]
      exact hkeep1 _ (keepOffs_lane hl) _ (hys l hl)
  have hso := hon.slotOut hce.1 hk1 (o := 464) (n := 56) (by decide) (by decide)
  -- What `place_value` reads: the prior words, the lanes, its pools (`ReadOk`, `TablesAt`).
  have hscrE : rspOf st1.data - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hce.1, BitVec.ofNat_add]; abel
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have slotF : ∀ {o n' : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' → ∀ p, InRange (c.slot o) n' p →
      InRange (c.R - 8#64) frameBytes p := fun hle hn' p hp ↦ by
    have := slot_range hnw hle hn' hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
    omega
  have scrN : ∀ p, scratchRet st1.data c.S p →
      InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := fun p h ↦ by
    unfold scratchRet at h
    rwa [hscrE] at h
  have hpoolR : ∀ t ∈ SegWalk.placeValueTables, ((addrOf t.1, t.2.length) : Region) ∈ roData :=
    fun t ht ↦ by
      simp only [roData, List.mem_append, List.mem_map]
      exact .inr ⟨_, mem_keccakRo_pv ht, rfl⟩
  have pool : ∀ t ∈ SegWalk.placeValueTables, ∀ i < t.2.length,
      st1.data.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i) ∧
      ¬ InRange (c.R - 8#64) frameBytes (addrOf t.1 + BitVec.ofNat 64 i) ∧
      ¬ scratchRet st1.data c.S (addrOf t.1 + BitVec.ofNat 64 i) := by
    intro t ht i hi
    have hq := hpoolR t ht
    have hnwq : NoWrap (addrOf t.1) t.2.length := (hon.held.roOk _ hq).2.1
    have hin : InRange (addrOf t.1) t.2.length (addrOf t.1 + BitVec.ofNat 64 i) :=
      Hints.inRange_off0 hi
    have hnf : ¬ InRange (c.R - 8#64) frameBytes (addrOf t.1 + BitVec.ofNat 64 i) := fun hf ↦
      WalkMem.not_inRange_of_apart (hon.held.ro _ hFr _ hq) hnw hnwq hf hin
    refine ⟨hs1' _ fun hw ↦ hnf (hW1 _ hw).1, hnf, fun h ↦ ?_⟩
    exact WalkMem.not_inRange_of_apart (hon.held.stack.2.2 _ hq) hnwq hon.stack_noWrap.1 hin
      (scrN _ h)
  have hreadP : SegWalk.ReadOk s.σ st1.data c.S (c.slot 464) (pw, 16 * n) := by
    have hT := hr.temp _ hpwm
    refine ⟨fun i hi ↦ hk1 _ (hT.2 _ (Hints.inRange_off0 hi)).1, hr.nowrap _ hpwm, fun i hi ↦ ?_⟩
    have hi' : i < 16 * n := hi
    obtain ⟨-, hown, -, hreg, -, hstk⟩ := hT.2 _ (Hints.inRange_off0 (b := pw) hi')
    show ¬ s.σ.own (pw + BitVec.ofNat 64 i) ∧ ¬ scratchRet st1.data c.S (pw + BitVec.ofNat 64 i) ∧
      ¬ InRange (c.slot 464) 24 (pw + BitVec.ofNat 64 i)
    exact ⟨hown, fun h ↦ hstk (scrN _ h),
      fun h ↦ hreg ⟨c.frameReg, hFr, slotF (o := 464) (n' := 24) (by decide) (by decide) _ h⟩⟩
  have hreads : ∀ r ∈ SegWalk.placeValueReads (c.slot 752),
      SegWalk.ReadOk s.σ st1.data c.S (c.slot 464) r ∧
        Apart (c.slot 464) placedBytes r.1 r.2 := by
    intro r hr'
    simp only [SegWalk.placeValueReads, List.mem_cons, List.mem_map] at hr'
    rcases hr' with rfl | ⟨t, ht, rfl⟩
    · have hL := hon.slotOut hce.1 hk1 (o := 752) (n := 200) (by decide) (by decide)
      show SegWalk.ReadOk s.σ st1.data c.S (c.slot 464) (c.slot 752, 200) ∧
        Apart (c.slot 464) 56 (c.slot 752) 200
      refine ⟨⟨hL.1, hL.2.1, fun i hi ↦ ?_⟩, ?_⟩
      · have hi' : i < 200 := hi
        have hin : InRange (c.slot 752) 200 (c.slot 752 + BitVec.ofNat 64 i) :=
          Hints.inRange_off0 hi'
        show ¬ s.σ.own (c.slot 752 + BitVec.ofNat 64 i) ∧
          ¬ scratchRet st1.data c.S (c.slot 752 + BitVec.ofNat 64 i) ∧
          ¬ InRange (c.slot 464) 24 (c.slot 752 + BitVec.ofNat 64 i)
        refine ⟨hL.2.2.1 _ ⟨_, List.mem_singleton_self _, hin⟩, fun h ↦ ?_, fun h ↦ ?_⟩
        · have hap : Apart (c.slot 752) 200 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
            have := hL.2.2.2.2
            rwa [hscrE] at this
          exact WalkMem.not_inRange_of_apart hap hL.2.1 hon.stack_noWrap.1 hin (scrN _ h)
        · have h1 := slot_range hnw (o := 752) (n := 200) (by decide) (by decide) hin
          have h2 := slot_range hnw (o := 464) (n := 24) (by decide) (by decide) h
          omega
      · unfold Apart
        rw [slot_toNat hnw (o := 464) (by decide), slot_toNat hnw (o := 752) (by decide)]
        omega
    · have hq := hpoolR t ht
      obtain ⟨hmq, hnwq, hownq⟩ := hon.held.roOk _ hq
      show SegWalk.ReadOk s.σ st1.data c.S (c.slot 464) (addrOf t.1, t.2.length) ∧
        Apart (c.slot 464) 56 (addrOf t.1) t.2.length
      refine ⟨⟨fun i hi ↦ hk1 _ (hmq i hi), hnwq, fun i hi ↦ ?_⟩, ?_⟩
      · have hi' : i < t.2.length := hi
        obtain ⟨-, hnf, hscr⟩ := pool t ht i hi'
        show ¬ s.σ.own (addrOf t.1 + BitVec.ofNat 64 i) ∧
          ¬ scratchRet st1.data c.S (addrOf t.1 + BitVec.ofNat 64 i) ∧
          ¬ InRange (c.slot 464) 24 (addrOf t.1 + BitVec.ofNat 64 i)
        exact ⟨hownq i hi', hscr,
          fun h ↦ hnf (slotF (o := 464) (n' := 24) (by decide) (by decide) _ h)⟩
      · exact Hints.apart_of_notIn (by decide) (keccakRoLabels_pos _ (mem_keccakRo_pv ht))
          hso.2.1 fun i hi h ↦ (pool t ht i hi).2.1 (slotF (o := 464) (n' := 56) (by decide)
            (by decide) _ h)
  have htabs : ProverAsm.Statement.TablesAt st1.data c.S SegWalk.placeValueTables := fun t ht ↦ by
    have hq := hpoolR t ht
    have hpvT := hon.held.wconsts.2.2.2.2.1.2.2.2 t ht
    refine ⟨⟨fun i hi ↦ (pool t ht i hi).1.trans (hpvT.1 i hi), hpvT.2⟩,
      ⟨fun i hi ↦ hk1 _ ((hon.held.roOk _ hq).1 i hi), (hon.held.roOk _ hq).2.1, ?_⟩⟩
    show Apart (addrOf t.1) t.2.length (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8)
    rw [hscrE]
    exact hon.held.stack.2.2 _ hq
  refine ((hpv s.σ prior ys x).at _).leaf hpc1
    ⟨P1.rt, hce.2, P1.align, by rw [hrdi]; exact hso, by rw [hrdxN, hplen], hlimbs, hlanes,
      hr8N,
      by
        rw [hplen, hnx]
        unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
          LeanVM.Semantics.keccakValueBytes
        omega,
      by rw [hrdi, hrsi, hplen]; exact hreadP,
      by rw [hrdi, hrcx]; exact hreads,
      htabs⟩
    (fun st4 hpc4 hrsp4 hpost ↦ ?_) fun st' h ↦ hstop st' (.inl h)
  -- `HoleKept`: the loop's states carry no hole (`On`, `Step`, `PutAt` do not ask it); the walk's
  -- `HoleKept` is its contract at the runtime that owns the hole's unmapped bytes (`HolePost`).
  obtain ⟨hdf4, σ', hv, hrp, hno, hvec, hlim4, hfills, hls, hhand, -⟩ := hpost
  rw [hrdi] at hrp hno hvec hfills
  have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce.1]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (c.slot 464) 56 p → OpScratch c s p := fun p hp ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hon.slot_spillF (o := 464) (n := 56) (by decide) (by decide)
      (by decide) hp
    exact ⟨h1, h2, h4⟩
  have hpvlen : (placeValue prior ys x).length = n := hwlen
  have hcapN : n ≤ hv.cap.toNat := by have := hvec.2.2.2; omega
  have hcap0 : hv.cap ≠ 0 := fun h ↦ by
    rw [h] at hcapN; have := P.le; simp at hcapN; omega
  set cap := hv.cap.toNat with hcapd
  set pv := hv.ptr with hpvd
  have hblk : hv.block 16 = [(pv, 16 * cap)] := by
    simp only [VecHdr.block, hcap0, ↓reduceIte]
    rfl
  rw [hblk] at hls hhand
  obtain ⟨hon4, kl4⟩ := hon.of_callOut hsl hce.1 hout hrp hno hls hhand hdf4 hrsp4'
  have hst4 := Step.of_callOut hon hsl hce.1 hout hrp hno hls hhand
  obtain ⟨-, hkeep4⟩ := hon.callOut_keep hsl hce hrp
  have hsv4 : ∀ r, calleeSaved r = true → reg st4.data r = reg st1.data r := fun r hr' ↦
    hrp.1.1 r hr'
  set s4 : LS := { s with σ := σ' } with hs4
  have hd : Handed c.S s.σ σ' (fun _ ↦ False) st1.data st4.data pv (16 * cap) :=
    hhand _ (List.mem_singleton_self _)
  have hpos : 0 < 16 * cap := by have := P.le; omega
  have hTp : TempSafe c s4 st4.data (pv, 16 * cap) := TempSafe.of_alloc hon hsl hpos hd
  have hof : ∀ b ∈ [(cb, 16), (pw, 16 * n)], TempSafe c s4 st4.data b ∧
      ∀ p, InRange b.1 b.2 p → st4.data.dmem.get? p = st.data.dmem.get? p := fun b hb ↦
    TempSafe.of_step hon4 hst4 (hr.temp b hb)
  have hapPv : ∀ b ∈ [(cb, 16), (pw, 16 * n)], Apart b.1 b.2 pv (16 * cap) := fun b hb ↦ by
    have hTb := hr.temp b hb
    refine Hints.apart_of_notIn hTb.1 hpos (hr.nowrap b hb) fun i hi hin ↦ ?_
    obtain ⟨hmp, hno', -⟩ := hTb.2 _ hin
    rcases (hd.2.2 i hi).1 with h1 | h1 | h1
    · exact hno' h1
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hk1 _ hmp) h1
    · exact h1
  have hst4' : Step c s0 s4 ([(cb, 16), (pw, 16 * n)] ++ [(pv, 16 * cap)]) m0 st4.data :=
    Step.trans_eb h0 hon hr.step hst4 fun b hb ↦ ⟨TempSafe.not_block (hr.temp b hb),
      (hr.temp b hb).1⟩
  -- The frame above `R` off `464(%rsp)`'s 56 bytes, from 6391.
  have hfr4 : ∀ {o n' v : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' →
      (o + n' ≤ 464 ∨ 520 ≤ o) → WordAt st.data.dmem (c.slot o) n' v →
      WordAt st4.data.dmem (c.slot o) n' v := fun {o n' _} hle hn' hd' hw' ↦ by
    have hw1 : WordAt xm.dmem (c.slot o) n' _ :=
      keep1 hle hn' (by simp) hw'
    refine wordAt_keep hw1 fun p hp ↦ hkeep4 p (E3.slot_above hnw hle hn' hp)
      (E5.Pre.slot_off_slot hnw hle hn' (by decide) (by decide) (by omega) hp)
  have hR4 : PRun c s0 L m0 [(cb, 16), (pw, 16 * n), (pv, 16 * cap)] s4 st4.data :=
    ⟨hon4, hst4', fun p hp ↦ by rw [kl4 p (.inl hp)]; exact hr.keeps p hp,
      hfr4 (by decide) (by decide) (by decide) hr.pc,
      hfr4 (by decide) (by decide) (by decide) hr.program,
      hfr4 (by decide) (by decide) (by decide) hr.steps,
      hfr4 (by decide) (by decide) (by decide) hr.count,
      fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact (hof _ hcbm).1
        · exact (hof _ hpwm).1
        · exact hTp,
      fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact hr.nowrap _ hcbm
        · exact hr.nowrap _ hpwm
        · exact hd.2.1,
      by
        have hpa := hr.apart
        refine List.Pairwise.cons (fun b hb ↦ ?_) (List.Pairwise.cons (fun b hb ↦ ?_)
          (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact List.rel_of_pairwise_cons hpa List.mem_cons_self
          · exact hapPv _ hcbm
        · rw [List.mem_singleton.1 hb]; exact hapPv _ hpwm⟩
  -- 6396: the result's header and fills to the frame.
  set env5 := c.env st4.data [] [] 0 with henv5
  have hb05 : env5.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf5 : env5.WFRo := hon4.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hr134 : reg st4.data .r13 = BitVec.ofNat 64 n :=
    (hsv4 .r13 rfl).trans ((hm1.regs .r13 _ hr131).trans P.r13)
  have hrbp4 : reg st4.data .rbp = cb :=
    (hsv4 .rbp rfl).trans ((hm1.regs .rbp _ hrbp1).trans P.rbp)
  have hm5 : Match env5 (sPV n) st4.data := by
    refine hon4.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_singleton] at hp; subst hp; exact hr134
  obtain ⟨lv5, hw5, hok5⟩ := walkOk_spec (pvRet_ok n hn4 P.le.2.1)
  have hokL5 : ∀ lf ∈ lv5, pvRetOk n lf = true := fun lf hlf ↦ List.all_eq_true.mp hok5 lf hlf
  refine walk_cases hpl hw5 hwf5 (fun lf hlf ↦ ?_) hpc4 hm5 fun lf hlf st5 ⟨hm5', _, hpc5⟩ ↦ ?_
  · have h := hokL5 lf hlf
    simp only [pvRetOk, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1.1.1.1.1.1.1]; trivial
  have h5 := hokL5 lf hlf
  simp only [pvRetOk, Bool.and_eq_true, isStop, decide_eq_true_eq, beq_iff_eq] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs5, hww5⟩, w976⟩, w728⟩, hcp5⟩, w56⟩, hrsp5⟩, hr135⟩, hrcx5⟩, hr125⟩,
    hrbx5⟩, hrbp5⟩ := h5
  rw [hs5] at hpc5
  obtain ⟨hR5, keep5, hblk5⟩ := hR4.slotLeaf h0 hwf5 hm5' (x := st5.data) rfl
    (E4.Deref.Tail.rsp_R hm5' hrsp5) rfl hww5 (by decide) (by decide) pvLim_ok
  have hcapL : env5.load 0 472 8 = BitVec.ofNat 64 cap := slot_load (o := 464) hvec.1
  have hptrL : env5.load 0 480 8 = BitVec.ofNat 64 pv.toNat := by
    have := hvec.2.1
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, E5.Pre.slot_off] at this
    exact slot_load (o := 472) this
  have hlenL : env5.load 0 488 8 = BitVec.ofNat 64 ws.length := by
    have := hvec.2.2.1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, E5.Pre.slot_off] at this
    exact slot_load (o := 480) this
  have hpvE : (Sym.load 0 480 8).eval env5 = pv := by
    show env5.load 0 480 8 = _
    rw [hptrL, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The fills, copied from `488(%rsp)` to `2176(%rsp)`.
  have hcp := Match.copy_bytes' hm5' hcp5 hb05 (by decide) fun i hi ↦ by
    rw [Env.base_eq hb05]
    exact (hon4.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by omega))).1
  have hfills5 : ∀ t (ht : t < 4), WordAt st5.data.dmem (c.slot (2176 + 8 * t)) 8
      (placeFillsOf prior (2 * x.val))[t].toNat := fun t ht ↦ by
    have hf := hfills t ht
    rw [E5.Pre.slot_off, show 464 + (24 + 8 * t) = 488 + 8 * t by omega] at hf
    refine wordAt_copy hf fun i hi ↦ ?_
    have := hcp (8 * t + i) (by omega)
    rw [Env.base_eq hb05] at this
    rw [c.slot_add, c.slot_add, show 2176 + 8 * t + 8 + i = 2184 + (8 * t + i) by omega,
      show 488 + 8 * t + 8 + i = 496 + (8 * t + i) by omega]
    exact this
  have kf5 : ∀ {o n' v : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' → (o + n' ≤ 464 ∨ 520 ≤ o) →
      [(0, 56, 64), (0, 728, 736), (0, 976, 984), (0, 2184, 2216)].all (fun q ↦
        decide (q.2.2 ≤ o + 8) || decide (o + 8 + n' ≤ q.2.1)) = true →
      WordAt st.data.dmem (c.slot o) n' v → WordAt st5.data.dmem (c.slot o) n' v :=
    fun hle hn' hd' hmiss hw' ↦ keep5 hle hn' hmiss (hfr4 hle hn' hd' hw')
  have hkp : KeepsP c md st5.data := P.keep.trans fun w hw v hv ↦
    kf5 (keepOffs_frame w hw).1 (keepOffs_frame w hw).2 (by
      have := keepOffs_off464 w hw; rw [hpB] at this; omega)
      (List.all_eq_true.1 pvLim_keep w hw) hv
  have hblk45 : ∀ b ∈ [(cb, 16), (pw, 16 * n), (pv, 16 * cap)], ∀ p, InRange b.1 b.2 p →
      st5.data.dmem.get? p = st4.data.dmem.get? p := hblk5
  have hcells5 : ∀ i' < n, WordAt st5.data.dmem (cb + BitVec.ofNat 64 (4 * i')) 4 (base + i') :=
    fun i' hi' ↦ wordAt_keep (P.cells i' hi') fun p hp ↦ by
      have hin := (inRange_sub (hr.nowrap _ hcbm) (N := 16) (o := 4 * i') (n := 4) (by omega)
        (by decide) hp).1
      rw [hblk45 _ List.mem_cons_self p hin, (hof _ hcbm).2 p hin]
  have hwords5 : LimbsAt st5.data.dmem pv ws := fun i hi ↦ by
    have hk : ∀ {o v : Nat}, o + 8 ≤ 16 * cap → WordAt st4.data.dmem (pv + BitVec.ofNat 64 o) 8 v →
        WordAt st5.data.dmem (pv + BitVec.ofNat 64 o) 8 v := fun ho hw' ↦
      wordAt_keep hw' fun p hp' ↦ hblk45 (pv, 16 * cap) (by simp) p
        (inRange_sub hd.2.1 (N := 16 * cap) (o := _) (n := 8) ho (by decide) hp').1
    exact ⟨hk (by omega) (hlim4 i hi).1, hk (by omega) (hlim4 i hi).2⟩
  have hmem0 : E5.placedWrite base ws sP.mem 0 = .ok s4.mem := by
    show (List.range 0).foldlM _ sP.mem = _
    rw [P.same.1]; rfl
  refine hgo st5 s4 pv cap hpc5 ⟨hR5, ⟨P.same.2.1, P.same.2.2.1, P.same.2.2.2.1,
    P.same.2.2.2.2.1, P.same.2.2.2.2.2⟩, hmem0, ⟨by rw [P.same.1]; exact hbound.1,
      by rw [P.same.1]; omega⟩, hbound.2.2, hkp.q, ⟨Nat.zero_le _, P.le.2.1, P.le.2.2, hcapN⟩, P.hb,
    hwlen, hcells5, hwords5,
    kf5 (by decide) (by decide) (by decide) (by decide) P.w424,
    kf5 (by decide) (by decide) (by decide) (by decide) P.w448,
    kf5 (by decide) (by decide) (by decide) (by decide) P.w744,
    leaf_word hm5' (o := 48) (by decide) w56 (by
      show reg st4.data .rbp = _; rw [hrbp4, BitVec.ofNat_toNat, BitVec.setWidth_eq]) cb.isLt,
    leaf_word hm5' (o := 720) (by decide) w728 hptrL pv.isLt,
    leaf_word hm5' (o := 968) (by decide) w976 hcapL hv.cap.isLt, hfills5, ?_, ?_, ?_, ?_, ?_,
    fun t ht ↦ by simpa [readCountsN] using hkp _ (keepOffs_cw ht) _ (hz t ht),
    by rw [P.same.1]; rfl⟩
  · exact (hm5'.regs .rbp _ hrbp5).trans hrbp4
  · show st5.data.regs.get64 .rbx = _
    rw [hm5'.regs .rbx _ hrbx5, hpvE, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  · exact hm5'.regs .r12 _ hr125
  · exact hm5'.regs .r13 _ hr135
  · show st5.data.regs.get64 .rcx = _
    rw [hm5'.regs .rcx _ hrcx5, shl4_eval hlenL (by omega), hwlen, Nat.sub_zero]


end

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
