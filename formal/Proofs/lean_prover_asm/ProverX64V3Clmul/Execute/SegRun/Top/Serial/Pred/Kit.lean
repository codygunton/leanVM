module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Core
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWin
public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Runtime.X64.CallRule

/-!
# `segments::run`'s serial part (x86-64): `predict`'s steps between templates

`PHeld … A g st`: the machine at a template `A` of the serial part, with `PCore`. Its steps:

- `PHeld.next`: a walk's leaf that writes the frame only, to a template whose windows are read-only (`WinS`);
- `PHeld.nextW`: a leaf that writes one window of an own block too;
- `PHeld.call`: a call that takes back own blocks and hands out others, or does neither;
- `PHeld.free`: `free` of an own block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_of leaf_rsp)

@[expose] public section

/-- **At a template of `predict`**: the machine, the base's ghosts, and `PCore` at its memory. -/
structure PHeld [Host] (c : Ctx) (it : BitVec 64) (w : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (tb : Option GPowHdr) (σ : RtState) (A : Cut2) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  at2 : At2 c.k c.m0 frameSize (Out c) NoH A (fun _ _ ↦ True) g st c.rel
  baseG : BaseG c it g
  df : st.data.df = false
  core : PCore c w es bl own tb σ st.data.dmem

/-- **A window of a live block** for a template: data memory, not wrapping, apart from the base's regions, outer
memory. -/
structure WinS [Kraken.Labels] (c : Ctx) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop where
  map : Mapped d b n
  noWrap : NoWrap b n
  apart : ∀ r ∈ Top.baseRegions c, Apart b n r.1 r.2
  out : ∀ i < n, Out c (b + BitVec.ofNat 64 i)

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl own : List Region} {tb : Option GPowHdr} {σ : RtState} {A B : Cut2} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- A template whose walk's calls return to `r`: its state reads no return address. -/
theorem PHeld.ret (h : PHeld c it w es bl own tb σ A g st) (r : Nat) (hS : stFree none A.S = true) :
    PHeld c it w es bl own tb σ { A with ret := r } g st :=
  ⟨{ pc := h.at2.pc
     fixed := h.at2.fixed
     wf := ⟨h.at2.wf.noWrap, h.at2.wf.mapped, h.at2.wf.disjointOf⟩
     m := Match.ret h.at2.m hS
     kept := h.at2.kept
     frame := h.at2.frame
     outer := h.at2.outer
     born := h.at2.born
     p := trivial }, h.baseG, h.df, h.core⟩

/-- The own blocks in another order. -/
theorem PHeld.perm {own' : List Region} (h : PHeld c it w es bl own tb σ A g st) (hp : own'.Perm own) :
    PHeld c it w es bl own' tb σ A g st :=
  ⟨h.at2, h.baseG, h.df, h.core.perm hp⟩

/-- **A word of the frame that the template knows**, `n` bytes at `R + o`. -/
theorem PHeld.word (h : PHeld c it w es bl own tb σ A g st) {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra)
    {o n : Nat} {v : Sym} (hw : (⟨0, o + 8, n, v⟩ : Write) ∈ A.words) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n ((v.eval (A.envAt c.k g st.data)).toNat % 256 ^ n) := by
  have h0 : (A.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (A.regions g)[0]? = _ by rw [Merge.regions_of h.baseG hra]; rfl)
  refine wordAt_of_digits (Nat.mod_lt _ (Nat.pow_pos (by decide))) fun i hi ↦ ?_
  have h1 := sc_known h.at2 hw (j := i) hi
  dsimp only at h1
  rw [h0, show c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) = c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; abel] at h1
  rw [h1, LibcWitness.byteOf_eq, LibcWitness.byte_digit _ n i hi]

/-- An 8-byte word of the frame. -/
theorem PHeld.word8 (h : PHeld c it w es bl own tb σ A g st) {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra)
    {o : Nat} {v : Sym} (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ A.words) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 (v.eval (A.envAt c.k g st.data)).toNat := by
  have h1 := h.word hra hw
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (v.eval (A.envAt c.k g st.data)).isLt (by decide))] at h1

/-- **A window of an own block.** -/
theorem PCore.win {d : DataMem} (h : PCore c w es bl own tb σ d) (hL : Layout c) {b : BitVec 64} {N : Nat}
    (hb : (b, N) ∈ bl ++ own) {x n : Nat} (hn : 0 < n) (hx : x + n ≤ N) :
    WinS c d (b + BitVec.ofNat 64 x) n := by
  have hl := h.sofar.live_of_lv hb
  have hnw := (h.sofar.apart.2.2 _ hl).2.1
  obtain ⟨h1, h2, h3, h4⟩ := Merge.win_of_live hL h.sofar hb hl (fun y hy ↦ by
    have hy' : y = (c.R - 8#64, 2456) ∨ y ∈ objRegions c := by
      simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      exact hy
    rcases hy' with rfl | hy'
    · exact apart_of_inRange (show 0 < 2456 by decide) (h.pos hb) fun q h1 h2 ↦
        (h.sofar.live_safe hl h2).2 (h.sofar.frame_stack h1)
    · exact h.sofar.objsLive y hy' _ hl) hn hx
  exact ⟨h1, h2, h3, h4⟩

/-- The windows of a template after an edge are fresh. -/
theorem fresh_win {m0 : MachineData} {m : MachineData} (hg : BaseG c it g) {rest : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ rest) (hborn : ∀ i < rest.length, 13 + i ∈ B.born)
    (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro)
    (hW : ∀ q ∈ rest, WinS c m.dmem (g q.1) q.2) : Fresh2 m0 m (Out c) B g 13 := by
  have hR := Merge.regions_of hg hrs
  have hget : ∀ r b k, 13 ≤ r → (B.regions g)[r]? = some (b, k) →
      ∃ q, rest[r - 13]? = some q ∧ g q.1 = b ∧ q.2 = k := fun r b k hr hb ↦ by
    rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length,
      List.getElem?_map] at hb
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨q, hq, congrArg Prod.fst e, congrArg Prod.snd e⟩
  intro r hr b k hb
  obtain ⟨q, hq, rfl, rfl⟩ := hget r b k hr hb
  have hk : r - 13 < rest.length := (List.getElem?_eq_some_iff.mp hq).1
  have hre : 13 + (r - 13) = r := Nat.add_sub_cancel' hr
  have W := hW q (List.mem_of_getElem? hq)
  refine ⟨W.map, W.noWrap, fun r2 b2 k2 hne h2 hor ↦ ?_, fun h ↦ absurd (hre ▸ hborn _ hk) h,
    fun _ i hi ↦ .inl (W.out i hi)⟩
  by_cases h13 : r2 < 13
  · rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at h2
    exact W.apart _ (List.mem_of_getElem? h2)
  · obtain ⟨q2, hq2, -, -⟩ := hget r2 b2 k2 (by omega) h2
    have hk2 : r2 - 13 < rest.length := (List.getElem?_eq_some_iff.mp hq2).1
    rcases hone with h1 | h1
    · omega
    · have e2 : 13 + (r2 - 13) = r2 := by omega
      rcases hor with h' | h'
      · exact absurd (hre ▸ h1 _ hk) h'
      · exact absurd (e2 ▸ h1 _ hk2) h'

/-- The region 0 of a template with the base's regions. -/
theorem region0 (hg : BaseG c it g) {rest : List (Nat × Nat)} (hrs : A.rs = baseRs ++ rest) :
    (A.regions g)[0]? = some (c.R - 8#64, 2456) := by
  rw [Merge.regions_of hg hrs]; rfl

/-- **A leaf into a template** whose windows `rest` are fresh. The leaf's ranges are `lim`; the core at the new
memory is given. -/
theorem PHeld.edge (hL : Layout c) (h : PHeld c it w es bl own tb σ A g st) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest)
    {bd : List (Sym × Nat)} (hbd : B.bounds = spillAligned ++ bd)
    (hborn : ∀ i < rest.length, 13 + i ∈ B.born) (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)} (hσ : ∀ q ∈ σs, 45 ≤ q.1)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B 13 S lim = true)
    (hcov : ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a →
      InLim (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) B.dirty a ∨ Out c a)
    (hW : ∀ q ∈ rest, WinS c st'.data.dmem (gOf σs (A.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data)).toNat < q.2)
    (hc : PCore c w es bl own tb σ st'.data.dmem) :
    PHeld c it w es bl own tb σ B (gOf σs (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c it (gOf σs (A.envAt c.k g st.data)) := h.baseG.of_gOf hσ fun _ ↦ rfl
  refine ⟨h.at2.next_out hm hpc hok (fresh_win hg' hrs hborn hone hW) hal (fun q hq ↦ ?_)
    (fun a h ↦ h.elim (fun h ↦ (hcov a h).imp id .inr) fun h ↦ False.elim h) trivial, hg',
    hm.df.trans h.df, hc⟩
  rw [hbd] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have h0 : ∀ r, r < 13 → (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).regions[r]? =
        (Top.baseRegions c)[r]? := fun r hr ↦ by
      show (B.regions (gOf σs (A.envAt c.k g st.data)))[r]? = _
      rw [Merge.regions_of hg' hrs, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
    exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
      ((h0 11 (by decide)).trans rfl) q hq
  · exact hbds q hq

/-- **A leaf that writes the frame only.** -/
theorem PHeld.next (_hpre : EntryPre c) (hL : Layout c) (h : PHeld c it w es bl own tb σ A g st)
    {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest)
    {bd : List (Sym × Nat)} (hbd : B.bounds = spillAligned ++ bd)
    (hborn : ∀ i < rest.length, 13 + i ∈ B.born) (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)} (hσ : ∀ q ∈ σs, 45 ≤ q.1)
    {lim : List (Nat × Nat × Nat)} (hlim : FrLim lim)
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true)
    (hok : edgeOk2 σs A B 13 S lim = true) (hcov : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hW : ∀ q ∈ rest, WinS c st.data.dmem (gOf σs (A.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data)).toNat < q.2) :
    PHeld c it w es bl own tb σ B (gOf σs (A.envAt c.k g st.data)) st' ∧
      Same c σ σ [] st.data.dmem st'.data.dmem := by
  have hw : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hl := leaf_of h.at2 (region0 h.baseG hra) h.core.sofar hm hw hlim
  exact ⟨h.edge hL hm hrs hbd hborn hone hpc hσ hok
    (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
      (fun _ h ↦ h) a (.inl h)).elim .inl fun h ↦ False.elim h)
    (fun q hq ↦ have W := hW q hq
      ⟨fun i hi ↦ hl.kept _ (W.map i hi), W.noWrap, W.apart, W.out⟩) hal hbds
    (h.core.leaf hL hl h64), .of_off hl.kept hl.out⟩

/-- **A walk's leaf that calls, before the call**: the core at the call's memory, RSP. -/
theorem PHeld.atCall (_hpre : EntryPre c) (hL : Layout c) (h : PHeld c it w es bl own tb σ A g st)
    {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : FrLim lim)
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) :
    rspOf st1.data = c.R - 8#64 ∧ PCore c w es bl own tb σ st1.data.dmem ∧ st1.data.df = false ∧
      Same c σ σ [] st.data.dmem st1.data.dmem ∧ Kept st.data.dmem st1.data.dmem := by
  have h0 := region0 h.baseG hra
  have hl := leaf_of h.at2 h0 h.core.sofar hm hw hlim
  exact ⟨leaf_rsp h0 hm hrsp, h.core.leaf hL hl h64, hm.df.trans h.df, .of_off hl.kept hl.out, hl.kept⟩

/-- The base's ghosts after a call. -/
theorem call_baseG {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {E : Env}
    (hg : BaseG c it g) (hσ : (σs.all fun q ↦ decide (45 ≤ q.1)) = true)
    (hex : ((exOf res resM).all fun j ↦ decide (45 ≤ j)) = true) (hv : ∀ j, E.vars j = g j)
    (m : MachineData) : BaseG c it (gC σs res resM E m) :=
  Merge.baseG_of_low hg fun j hj ↦ by
    rw [gC_gok σs res resM E m j (Bool.eq_false_iff.mpr fun hc' ↦ by
      have := List.all_eq_true.mp hex j (by simpa using hc')
      simp only [decide_eq_true_eq] at this
      omega)]
    unfold sv
    have : σs.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := List.all_eq_true.mp hσ q hq
      simp only [decide_eq_true_eq] at this
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [this]
    exact hv j

/-- **A call between two templates without windows** that takes back the own blocks `bs`: from the leaf `S` (its
machine `st1`), the callee's contract `hspec` with its stops `Stp`; `hQ` gives, from the callee's postcondition,
the runtime's part and the core after it. -/
theorem PHeld.call (hpre : EntryPre c) (hL : Layout c) {bs : List Region} {own' : MachineData → List Region}
    (h : PHeld c it w es bl own tb σ A g st) (hra : A.rs = baseRs) (hbs : ∀ b ∈ bs, b ∈ own) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)} (hlim : FrLim lim)
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) {l : Label} {i' : Nat}
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call l i')) {Stp : MachineState → Prop}
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Qc m s.data) ∨ Stp s)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i') (hBr : B.rs = baseRs) (hBa : B.aliases = []) (hBb : B.bounds = spillAligned ++ [])
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} (hσ : (σs.all fun q ↦ decide (45 ≤ q.1)) = true)
    (hex : ((exOf res resM).all fun j ↦ decide (45 ≤ j)) = true)
    (hok : callOk2 σs res resM A B 13 S lim clim [] = true)
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → InLim (A.envAt c.k g st.data) clim a ∨ InRegions bs a)
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data → ∃ σ',
      RtPostRel c.rt (c.S + walkFrame) σ σ' G (InRegions bs) st1.data st2.data ∧ st2.data.df = false ∧
        PCore c w es bl (own' st2.data) tb σ' st2.data.dmem ∧ Same c σ σ' bs st1.data.dmem st2.data.dmem) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ σ',
      PHeld c it w es bl (own' st2.data) tb σ' B (gC σs res resM (A.envAt c.k g st.data) st2.data) st2 ∧
        Qc st1.data st2.data ∧ Same c σ σ' bs st.data.dmem st2.data.dmem) ∨ Stp st2) st1 := by
  have hra' : A.rs = baseRs ++ [] := by rw [hra, List.append_nil]
  have hBr' : B.rs = baseRs ++ [] := by rw [hBr, List.append_nil]
  have hw : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  obtain ⟨hrsp1, hc1, hdf1, hs1, hk1⟩ := h.atCall hpre hL hra' hm hrsp hw hlim h64
  have hso1 := hc1.sofar
  have hp1 := hc1.pre hpre hL
  set E := A.envAt c.k g st.data with hE
  have hAR : A.regions g = Top.baseRegions c := by
    rw [Merge.regions_of h.baseG hra', List.map_nil, List.append_nil]
  have hEr : ∀ {r : Nat} {b : BitVec 64} {k : Nat}, E.regions[r]? = some (b, k) →
      (Top.baseRegions c)[r]? = some (b, k) := fun {r b k} hr ↦ by
    have hr' : (A.regions g)[r]? = some (b, k) := hr
    rwa [hAR] at hr'
  have hlv : ∀ b ∈ bs, b ∈ bl ++ own := fun b hb ↦ List.mem_append_right _ (hbs b hb)
  have hlive : ∀ b ∈ bs, b ∈ σ.live := fun b hb ↦ hso1.live_of_lv (hlv b hb)
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) →
      ∀ i < k, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b k hr i hi ↦ hk1 _ (h.at2.wf.mapped r b k hr i hi)
  have happ : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → ∀ i < k,
      ¬ (σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data (c.S + walkFrame) (b + BitVec.ofNat 64 i) ∨
        InRegions bs (b + BitVec.ofNat 64 i)) := fun r b k hr i hi ↦ by
    have hbs' : ¬ InRegions bs (b + BitVec.ofNat 64 i) := fun ⟨y, hy, hin⟩ ↦ by
      have hbm := List.mem_of_getElem? (hEr hr)
      have hW := hc1.win hL (b := y.1) (N := y.2) (hlv y hy) (x := 0) (hc1.pos (hlv y hy)) (by omega)
      rw [show y.1 + BitVec.ofNat 64 0 = y.1 from BitVec.add_zero _] at hW
      exact not_inRange_of_apart' (hW.apart _ hbm) hW.noWrap (hL.noWrap _ hbm) hin (inRange_off0 hi)
    rintro (ha | ha | ha)
    · by_cases hr' : r ∈ wIdx
      · exact not_out_of_wIdx hr' (hEr hr) hi (hso1.out_of_own ha)
      · exact (serial_static hL hso1 hp1 (hEr hr) hr' hi).1.1 ha
    · by_cases hr' : r ∈ wIdx
      · exact not_out_of_wIdx hr' (hEr hr) hi (hso1.out_of_calleeScratch hL hrsp1 ha)
      · exact (serial_static hL hso1 hp1 (hEr hr) hr' hi).2.1
          (scratchRet_of_scratch (scratch_callee hrsp1 ha))
    · exact hbs' ha
  refine (At2.callS (Stp := Stp) (B := B) (P' := fun _ m ↦ Qc st1.data m) (H' := NoH) h.at2 hm hpc hspec hPc hi
    (σ := σs) (res := res) (resM := resM) (p := 13) (lim := lim) (clim := clim) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + walkFrame) a ∨ InRegions bs a ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 hpost ↦ ?_).mono fun st2 h2 ↦ h2.imp_left fun h2 ↦ ?_
  · obtain ⟨σ', hrt, -, -, -⟩ := hQ st2 hpost
    have hg' := call_baseG h.baseG hσ hex (E := E) (fun _ ↦ rfl) st2.data
    have hRB : ∀ r : Nat, (B.envAt c.k (gC σs res resM E st2.data) st2.data).regions[r]? =
        (Top.baseRegions c)[r]? := fun r ↦ by
      show (B.regions (gC σs res resM E st2.data))[r]? = _
      rw [Merge.regions_of hg' hBr', List.map_nil, List.append_nil]
    have hlen : B.rs.length ≤ 13 := by rw [hBr]; exact Nat.le_refl _
    refine ⟨CallEff.of_rt_give hrt hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
        (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha)) hG
        (fun a ⟨b, hb, hin⟩ ↦ .inl (hso1.out_of_live hL (hlive b hb) hin))
        (fun a ha ↦ ⟨ha, have ⟨b, hb, hin⟩ := ha; hso1.lv_rel hL (hlv b hb) hin⟩) hmapped happ,
      (fun q hq ↦ by cases hq), fresh2_none hlen, (fun q hq ↦ by rw [hBa] at hq; cases hq),
      fun q hq ↦ ?_, fun a ha' ↦ ?_, hpost⟩
    · rw [hBb, List.append_nil] at hq
      exact spill_ok hg' hL ((hRB 0).trans rfl) ((hRB 10).trans rfl) ((hRB 11).trans rfl) q hq
    · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv
        (fun _ h ↦ h) a ha').elim .inl fun h ↦ .inr (.inl h)
  · obtain ⟨σ', hrt, hdf2, hc2, hs2⟩ := hQ st2 h2.p
    refine ⟨σ', ⟨⟨h2.pc, h2.fixed, h2.wf, h2.m, h2.kept, h2.frame, h2.outer, h2.born, trivial⟩,
      call_baseG h.baseG hσ hex (fun _ ↦ rfl) st2.data, hdf2, hc2⟩, h2.p, hs1.trans hs2⟩

/-- **`free` of an own block** `(x, n)` between two templates without windows. -/
theorem PHeld.free (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame))
    {L1 L2 : List Region} {x : BitVec 64} {n : Nat}
    (h : PHeld c it w es bl (L1 ++ ([(x, n)] ++ L2)) tb σ A g st) (hra : A.rs = baseRs) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)} (hlim : FrLim lim)
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) {i' : Nat}
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "free" i')) (hrdi : reg st1.data .rdi = x)
    (hi : B.i = i') (hBr : B.rs = baseRs) (hBa : B.aliases = []) (hBb : B.bounds = spillAligned ++ [])
    {σs : List (Nat × Sym)} (hσ : (σs.all fun q ↦ decide (45 ≤ q.1)) = true)
    (hok : callOk2 σs [] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim).all (covered σs [] A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ σ',
      PHeld c it w es bl (L1 ++ L2) tb σ' B (gC σs [] [] (A.envAt c.k g st.data) st2.data) st2 ∧
        Same c σ σ' [(x, n)] st.data.dmem st2.data.dmem) st1 := by
  have hra' : A.rs = baseRs ++ [] := by rw [hra, List.append_nil]
  have hw : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  obtain ⟨hrsp1, hc1, hdf1, -, -⟩ := h.atCall hpre hL hra' hm hrsp hw hlim h64
  have hso1 := hc1.sofar
  have hb : (x, n) ∈ bl ++ (L1 ++ ([(x, n)] ++ L2)) := by simp
  have hbσ := hso1.live_of_lv hb
  have hx0 : x ≠ 0 := (hso1.apart.2.2 _ hbσ).2.2.1
  have hPc : FreePre c.rt (c.S + walkFrame) σ n st1.data ∧ CallRule st1.data :=
    ⟨freePre_live (hso1.rtPre_callee hrsp1) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hbσ) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]
      exact fun i hi hs ↦ (hso1.live_safe hbσ (inRange_off0 hi)).2
        (scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp1 hs)))), hso1.callRule hL hrsp1 hdf1⟩
  have hin : ∀ p, InRange x n p → InRegions [(x, n)] p := fun p hp ↦ ⟨_, List.mem_singleton_self _, hp⟩
  have hin' : ∀ p, InRegions [(x, n)] p → InRange x n p := fun p ⟨r, hr, hp⟩ ↦ by
    rw [List.mem_singleton] at hr; subst hr; exact hp
  refine (h.call hpre hL (bs := [(x, n)]) (own' := fun _ ↦ L1 ++ L2) hra (fun b hb ↦ by
    rw [List.mem_singleton] at hb; subst hb; simp) hm hrsp hlim h64 hpc (Stp := fun _ ↦ False)
    (Qc := fun m m' ↦ FreePost c.rt (c.S + walkFrame) σ n m m' ∧ m'.df = false)
    (fun m hm ↦ (hfree σ n m hm).mono fun _ h' ↦ .inl h') hPc hi hBr hBa hBb (resM := []) (clim := []) hσ rfl hok
    (by rw [List.append_nil]; exact hcv) (G := InRegions [(x, n)]) (fun _ ha ↦ .inr ha)
    fun st2 hpost ↦ ?_).mono fun st2 h' ↦ h'.elim (fun ⟨σ', h1, _, h2⟩ ↦ ⟨σ', h1, h2⟩) False.elim
  obtain ⟨⟨σ', hcase, hhole⟩, hdf2⟩ := hpost
  rcases hcase with ⟨h0', -⟩ | ⟨-, hrt, hl⟩
  · rw [hrdi] at h0'
    exact absurd h0' hx0
  rw [hrdi] at hrt hl
  have e : InRange x n = InRegions [(x, n)] := funext fun p ↦ propext ⟨hin p, hin' p⟩
  rw [e] at hrt
  have hsw : LiveSwap σ σ' [(x, n)] [] := fun b ↦ by
    rw [hl]
    have hnd : σ.live.Nodup := nodup_live hso1.apart
    rw [hnd.mem_erase_iff]
    simp only [List.mem_singleton, List.not_mem_nil, or_false]
    tauto
  obtain ⟨hc2, hs2⟩ := hc1.swap (nb := []) hpre hL hrsp1 (fun p hp ↦ .inr hp) hrt hrt.2.2.2.2.1 hhole
    ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩ (fun b hb ↦ absurd hb List.not_mem_nil) hsw
  exact ⟨σ', hrt, hdf2, hc2, hs2⟩

/-! ## Stacks -/

omit [Host] in
/-- The stack below `r`: `A` bytes of it among `B`. -/
theorem stk_sub {r p : BitVec 64} {A B : Nat} (h : A ≤ B) (hB : B ≤ r.toNat)
    (hp : InRange (r - BitVec.ofNat 64 A) A p) : InRange (r - BitVec.ofNat 64 B) B p := by
  have hr := r.isLt
  rw [KeccakGkr.inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hp ⊢
  omega

omit [Host] in
/-- The stack below `r` with the return address does not wrap. -/
theorem stk_noWrap {r : BitVec 64} {B : Nat} (hB : B ≤ r.toNat) (hr : r.toNat + 8 ≤ 2 ^ 64) :
    NoWrap (r - BitVec.ofNat 64 B) (B + 8) := by
  unfold NoWrap
  rw [KeccakGkr.toNat_sub_of_le hB]
  omega

/-! ## Steps that keep the ghosts -/

/-- The frame's words that a leaf may write: all but the word `64` and the pushed registers. -/
@[expose] def limA : List (Nat × Nat × Nat) := [(0, 0, 72), (0, 80, 2400)]

omit [Host] in
theorem limA_fr : FrLim limA := by decide

omit [Host] in
/-- A `Vec` without a block. -/
theorem block_nil {h : VecHdr} (h0 : h.cap = 0) (n : Nat) : h.block n = [] := by
  unfold VecHdr.block; rw [ite_eq_left h0]

omit [Host] in
/-- A `Vec`'s block. -/
theorem block_one {h : VecHdr} (h0 : h.cap ≠ 0) (n : Nat) : h.block n = [(h.ptr, n * h.cap.toNat)] := by
  unfold VecHdr.block; rw [ite_eq_right h0]

/-- **A leaf without a call to a template without windows, the ghosts kept.** -/
theorem PHeld.plain (hpre : EntryPre c) (hL : Layout c) (h : PHeld c it w es bl own tb σ A g st)
    (hra : A.rs = baseRs) {S : SState} (hm : Match (A.envAt c.k g st.data) S st'.data) (hrs : B.rs = baseRs)
    (hBa : B.aliases = []) (hBb : B.bounds = spillAligned ++ []) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    {lim : List (Nat × Nat × Nat)} (hlim : FrLim lim)
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true)
    (hok : edgeOk2 [] A B 13 S lim = true) (hcov : (A.dirty ++ lim).all (covered [] [] A B) = true) :
    PHeld c it w es bl own tb σ B g st' ∧ Same c σ σ [] st.data.dmem st'.data.dmem :=
  h.next hpre hL (ra := []) (by rw [hra, List.append_nil]) hm (rest := []) (by rw [hrs, List.append_nil]) hBb
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc (σs := [])
    (fun _ hq ↦ absurd hq List.not_mem_nil) hlim h64 hok hcov (fun _ hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd (hBa ▸ hq) List.not_mem_nil) (fun _ hq ↦ absurd hq List.not_mem_nil)

/-- **A `Vec`'s block freed**, the ghosts kept. -/
theorem PHeld.freeVec (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) {v : VecHdr} {n : Nat}
    {L1 L2 : List Region} {st1 : MachineState}
    (h : PHeld c it w es bl (L1 ++ (v.block n ++ L2)) tb σ A g st) (hv : v.cap ≠ 0) (hra : A.rs = baseRs)
    {S : SState} (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {j : Nat} (hrdi : S.reg .rdi = some (.var j)) (hj : g j = v.ptr) {lim : List (Nat × Nat × Nat)}
    (hlim : FrLim lim) (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "free" B.i)) (hBr : B.rs = baseRs)
    (hBa : B.aliases = []) (hBb : B.bounds = spillAligned ++ [])
    (hok : callOk2 [] [] [] A B 13 S lim [] [] = true) (hcv : (A.dirty ++ lim).all (covered [] [] A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ σ', PHeld c it w es bl (L1 ++ L2) tb σ' B g st2 ∧
      Same c σ σ' (v.block n) st.data.dmem st2.data.dmem) st1 := by
  rw [block_one hv] at h ⊢
  exact h.free hpre hL hfree hra hm hrsp hlim h64 hpc ((hm.regs .rdi _ hrdi).trans hj) rfl hBr hBa hBb rfl hok hcv

/-- A `cmpq $0, …; je` of a capacity's word: taken. -/
theorem cap_zero {E : Env} {j : Nat} {v : VecHdr} (hj : E.vars j = v.cap)
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval E = true) : v.cap = 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hj] using h

/-- Not taken. -/
theorem cap_pos {E : Env} {j : Nat} {v : VecHdr} (hj : E.vars j = v.cap)
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval E = false) : v.cap ≠ 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hj] using h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
