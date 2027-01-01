module

public import ProverAsm.Commit.X64.Rows.TailCuts
public import ProverAsm.Commit.X64.Rows.PartsFacts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.TailCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public import ProverAsm.Runtime.X64.CallRule
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword kept before its deep layers: the code after the dispatch

The dispatch writes the pool, the threads' memory and the scratches, so the cuts before it do not go on. The tail starts
again from a machine `m` that has the registers of the entry of `rows` and the memory after the dispatch, as if `rows`
were called there. The runtime state `σv` of this start owns also the parts and the places, which the tail frees.

- `free_held`: a call of `free` from a leaf, to the next cut.
- `TailPre`: what the tail needs at 1528. `tail_run`: from there to the return.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

sym_walk wTa := run code jtT cutsT ta.i ta.S
sym_walk wTb := run code jtT cutsT tb.i tb.S
sym_walk wTc := run code jtT cutsT tc.i tc.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σv σ : RtState} {m : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A `free` of the live block `(p, n)`**, whose bytes `σv` owns, from a leaf of a cut to the cut `B`. -/
theorem free_held (hC : Ctx 608 S [] σv m) (h16 : (rspOf m).toNat % 16 = 8) (hSr : Sr + 608 ≤ S) (hfree : FreeSpec rt Sr)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) c P g st (rtRel σv.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σv S m c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none)
    (hdf : st.data.df = false) (hrt : RtOk rt σv m σ st.data) {p : BitVec 64} {n : Nat} (hlv : (p, n) ∈ σ.live)
    (hown : ∀ i < n, σv.own (p + BitVec.ofNat 64 i)) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "free" i)) {B : Cut2} (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) (hdi : reg st1.data .rdi = p) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs [] [] c B M Sy lim [] [] = true) (hB : B.rs.length ≤ M)
    (hl : WriteOk M [1] c lim = true) (hcv : (c.dirty ++ lim ++ []).all (covered σs (exOf [] []) c B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ d2 σ', d2.df = false → RtOk rt σv m σ' d2 → σ'.live = σ.live.erase (p, n) →
      P' (gC σs [] [] (c.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) B P' g' st2
      (rtRel σv.own)) st1 := by
  have hrt1 := rtOk_leaf hC hA hstd hm (callOk2_within hok) hl hrt fun r hr b z h => by
    rw [show (c.envAt k g st.data).regions[r]? = none from hno r hr] at h; cases h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σv.own) m.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 608 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hp0 : p ≠ 0 := (hrt1.rtAt.2.1.2.2 _ hlv).2.2.1
  have hin : ∀ a, InRange p n a → σv.own a := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := InRange.exists ha
    exact hown j hj
  have hPc : FreePre rt Sr σ n st1.data ∧ CallRule st1.data :=
    ⟨freePre_live (callee_rtPre_rt hC hSr hrsp hk0 hrt1) (by rw [show st1.data.regs.get64 .rdi = p from hdi]; exact hlv)
      fun j hj h => by
        rw [show st1.data.regs.get64 .rdi = p from hdi] at h
        exact hC.own _ (callee_stack hC hSr hrsp h).1 (hown j hj), .of_sub h16 hrsp (by decide) ((df_leaf hm).trans hdf)⟩
  have hlt : ∀ {r : Nat} {b : BitVec 64} {y : Nat}, (c.regions g)[r]? = some (b, y) → r < M := fun {r b y} h => by
    rcases Nat.lt_or_ge r M with h' | h'
    · exact h'
    · rw [hno r h'] at h; cases h
  refine Eventually.mono (At2.call hA hm hpc (hfree σ n) hPc hi (P' := P') (H' := Hp σv m) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange p n a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hcase, hhk⟩, hdf2⟩
  obtain ⟨h0, -⟩ | ⟨-, hpost, hl2⟩ := hcase
  · exact absurd (hdi.symm.trans h0) hp0
  rw [hdi] at hpost hl2
  have hrt2 : RtOk rt σv m σ' st2.data := by
    refine ⟨⟨hpost.inv, hpost.apart, hpost.got⟩, fun a h => ?_, hrt1.hole.trans hhk,
      hpost.threads.1.trans hrt1.threads.1, hpost.threads.2.trans hrt1.threads.2⟩
    rcases hpost.owns a h with h | h | h
    · exact hrt1.own a h
    · exact hk0.isNoneRt h
    · exact .inl (hin a h)
  refine ⟨CallEff.of_rt_free hpost hk0 hrt1.own (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => .inl (hin a h))
      (fun r b y hr u hu => hk1 _ (hA.wf.mapped r b y hr u hu)) (fun r b y hr u hu h => ?_),
    (fun c hc => by cases hc), fresh2_none hB, (by rw [hal]; exact fun q hq => by cases hq),
    (by rw [hbd]; exact fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    hP _ _ hdf2 hrt2 hl2⟩
  rcases h with h | h | h
  · exact reg0_not_own hC hstd hrt1 (hlt hr) hr hu h
  · exact scratch_miss hC hSr hstd hrsp (fun r h5 b y hr => absurd (hlt hr) (by omega)) hr hu h
  · exact ((reg0_ok hC hstd (hlt hr) hr).2 u hu).2 (hin _ h)

/-! ## The start of the tail -/

/-- The frame's words that the tail reads: offset, size, value. `f` is the flag's word. -/
def tailW [Kraken.Labels] (m : MachineData) (out f : BitVec 64) : List (Nat × Nat × BitVec 64) :=
  [(600, 8, reg m .rbp), (592, 8, reg m .r15), (584, 8, reg m .r14), (576, 8, reg m .r13), (568, 8, reg m .r12),
    (560, 8, reg m .rbx), (344, 8, reg m .rdi), (72, 8, out), (48, 4, f)]

/-- **What the tail needs at 1528.** `m` has the registers of the entry of `rows` and the memory of `st`. The parts `pt`
and the places `pl` are live blocks, and `σv` owns their bytes. -/
structure TailPre (k : Nat) (rt : Runtime) (S : Nat) (σv σ : RtState) (m : MachineData) (out f : BitVec 64) (tot : Nat)
    (pt pl : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1528)
  mem : st.data.dmem = m.dmem
  df : st.data.df = false
  rsp : rspOf st.data = rspOf m - BitVec.ofNat 64 600
  rbp : reg st.data .rbp ≠ 0
  r13 : reg st.data .r13 = BitVec.ofNat 64 tot
  r14 : reg st.data .r14 = pt.1
  r15 : reg st.data .r15 = pl.1
  words : ∀ w ∈ tailW m out f, ∀ i < w.2.1,
    m.dmem.get? (rspOf m - BitVec.ofNat 64 608 + BitVec.ofNat 64 (w.1 + i)) = some (NativeRustcX64.Sym.byteOf w.2.2 i)
  flag : low .W8 f = 0
  al : (rspOf m).toNat % 16 = 8
  ctx : Ctx 608 S [] σv m
  rt : RtOk rt σv m σ st.data
  resNw : NoWrap (reg m .rdi) 24
  res : ∀ i < 24, Mine [] σv S m (reg m .rdi + BitVec.ofNat 64 i)
  resGot : GotApart (reg m .rdi) 24
  ptLive : pt ∈ σ.live
  plLive : pl ∈ σ.live
  ne : pl ≠ pt
  ptOwn : ∀ i < pt.2, σv.own (pt.1 + BitVec.ofNat 64 i)
  plOwn : ∀ i < pl.2, σv.own (pl.1 + BitVec.ofNat 64 i)
  slot : ∀ i < 8, ¬σv.own (gotAddr "free" + BitVec.ofNat 64 i)

/-- The ghosts of the tail. -/
def gT [Kraken.Labels] (m : MachineData) (out f bp : BitVec 64) (tot : Nat) (pt pl : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 24 then pl else if j = 38 then BitVec.ofNat 64 tot else if j = 40 then out else if j = 41 then pt
  else if j = 54 then f else if j = 55 then bp else if j = 57 then gotAddr "free" else fixedG m 608 j

/-- What stays true through the tail: the ghosts, the runtime, and its live blocks `l`. -/
structure TailG (rt : Runtime) (σv : RtState) (m : MachineData) (out f : BitVec 64) (tot : Nat) (pt pl : BitVec 64)
    (l : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g57 : g 57 = gotAddr "free"
  g55 : g 55 ≠ 0
  g54 : g 54 = f
  g24 : g 24 = pl
  g41 : g 41 = pt
  g38 : g 38 = BitVec.ofNat 64 tot
  g40 : g 40 = out
  rt : ∃ σ, RtOk rt σv m σ d ∧ σ.live = l

variable {out f : BitVec 64} {tot : Nat} {pt pl : BitVec 64 × Nat}

/-- **The three regions of a cut of the tail.** -/
theorem tail_std {d : MachineData} (hrt : RtOk rt σv m σ d) (hnw : NoWrap (reg m .rdi) 24)
    (hres : ∀ i < 24, Mine [] σv S m (reg m .rdi + BitVec.ofNat 64 i)) (hgot : GotApart (reg m .rdi) 24)
    (hslot : ∀ i < 8, Mine [] σv S m (gotAddr "free" + BitVec.ofNat 64 i))
    (hrs : c.rs = [(17, 616), (5, 24), (57, 8)]) (h17 : g 17 = rspOf m - BitVec.ofNat 64 608)
    (h5 : g 5 = reg m .rdi) (h57 : g 57 = gotAddr "free") : StdCut 608 3 [1] [] σv S m c g := by
  have hr : c.regions g = [(rspOf m - BitVec.ofNat 64 608, 616), (reg m .rdi, 24), (gotAddr "free", 8)] := by
    rw [← h17, ← h5, ← h57]
    show c.rs.map _ = _
    rw [hrs]; rfl
  refine ⟨by rw [hr]; rfl, fun i b n h0 h3 h => ?_, fun i hi b n h => ?_, fun i hi => ?_⟩
  · rw [hr] at h
    match i, h0, h3, h with
    | 1, _, _, h => cases h; exact ⟨by decide, hnw, hres⟩
    | 2, _, _, h => cases h; exact ⟨by decide, (hrt.rtAt.2.2.1 "free" (by simp [runtimeSyms])).2.1, hslot⟩
  · obtain rfl := List.mem_singleton.mp hi
    rw [hr] at h
    cases h
    exact hgot
  · obtain rfl := List.mem_singleton.mp hi
    decide

/-- The GOT slot of `free` is the tail's to read. -/
theorem slot_mine (hC : Ctx 608 S [] σv m) (hrt : RtOk rt σv m σ m) {i : Nat} (hi : i < 8)
    (hown : ¬σv.own (gotAddr "free" + BitVec.ofNat 64 i)) : Mine [] σv S m (gotAddr "free" + BitVec.ofNat 64 i) :=
  ⟨by rw [GotSlots.byte hrt.rtAt.2.2 (by simp [runtimeSyms]) hi]; rfl, hown,
    hC.got "free" (by simp [runtimeSyms]) i hi, not_inRegions_nil⟩

namespace TailPre
variable (h : TailPre k rt S σv σ m out f tot pt pl st)
include h

theorem rt' : RtOk rt σv m σ m := by
  obtain ⟨h1, h2, -, h3⟩ := h.rt
  rw [h.mem] at h1
  exact ⟨h1, h2, HoleKept.refl m, h3⟩

theorem slot_mine' {i : Nat} (hi : i < 8) : Mine [] σv S m (gotAddr "free" + BitVec.ofNat 64 i) :=
  slot_mine h.ctx h.rt' hi (h.slot i hi)

/-- A cut of the tail is a standard cut. -/
theorem std (hrs : c.rs = [(17, 616), (5, 24), (57, 8)]) (h57 : g 57 = gotAddr "free")
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) c P g st' (rtRel σv.own)) :
    StdCut 608 3 [1] [] σv S m c g :=
  tail_std h.rt' h.resNw h.res h.resGot (fun _ hi => h.slot_mine' hi) hrs (base17 hA) (hA.fixed.regs .rdi) h57

end TailPre

omit [Host] in
/-- The regions of a cut of the tail. -/
theorem tail_regions {ghost : Nat → BitVec 64} (hrs : c.rs = [(17, 616), (5, 24), (57, 8)]) :
    c.regions ghost = [(ghost 17, 616), (ghost 5, 24), (ghost 57, 8)] := by
  show c.rs.map _ = _
  rw [hrs]; rfl

/-- **The start of the tail.** -/
theorem tail_start (h : TailPre k rt S σv σ m out f tot pt pl st) :
    ∃ g, At2 k m 608 (Out 608 [] σv S m) (Hp σv m) ta (TailG rt σv m out f tot pt.1 pl.1 σ.live) g st
      (rtRel σv.own) := by
  have hC := h.ctx
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m) (n := 608) (by omega)
  generalize hg : gT m out f (reg st.data .rbp) tot pt.1 pl.1 = g
  have g17 : g 17 = rspOf m - BitVec.ofNat 64 608 := by rw [← hg]; rfl
  have g57 : g 57 = gotAddr "free" := by rw [← hg]; rfl
  have g5 : g 5 = reg m .rdi := by rw [← hg]; rfl
  have hreg : (ta.envAt k g st.data).regions = [(rspOf m - BitVec.ofNat 64 608, 616), (reg m .rdi, 24),
      (gotAddr "free", 8)] := by
    rw [← g17, ← g57, ← g5]
    exact tail_regions rfl
  have b0 : (ta.envAt k g st.data).base 0 = rspOf m - BitVec.ofNat 64 608 := Env.base_eq (n := 616) (by rw [hreg]; rfl)
  have b1 : (ta.envAt k g st.data).base 1 = reg m .rdi := Env.base_eq (n := 24) (by rw [hreg]; rfl)
  have b2 : (ta.envAt k g st.data).base 2 = gotAddr "free" := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  have hrt := h.rt'
  have hfree : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hslot := fun i hi => h.slot_mine' (i := i) hi
  have hnwS := (hrt.rtAt.2.2.1 "free" hfree).2.1
  have hfrM : ∀ i < 616, (m.dmem.get? (rspOf m - BitVec.ofNat 64 608 + BitVec.ofNat 64 i)).isSome ∧
      scratchRet m S (rspOf m - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(frame_ok hC (frame_in hC (j := i) hi).1 (frame_in hC (j := i) hi).2).1,
      frame_stack hC (frame_in hC (j := i) hi).1 (frame_in hC (j := i) hi).2⟩
  have apF : ∀ {q : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, Mine [] σv S m (q + BitVec.ofNat 64 i)) →
      Apart (rspOf m - BitVec.ofNat 64 608) 616 q n := fun hn hq =>
    apart_of_sep (Q := scratchRet m S) (by decide) hn (fun i hi => (hfrM i hi).2) fun i hi => (hq i hi).2.2.1
  have ap1 := apF (by decide) h.res
  have ap2 := apF (by decide) hslot
  have ap12 : Apart (reg m .rdi) 24 (gotAddr "free") 8 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he => blk_not_got h.resGot (by norm_num) hi hfree hj he
  refine ⟨g, h.pc, ⟨fun r => ?_, by rw [← hg]; rfl, by rw [g17]; exact BitVec.sub_add_cancel _ _⟩,
    ⟨fun r b z hb => ?_, fun r b z hb i hi => ?_, fun r r' b b' z z' hro hne hb hb' => ?_⟩,
    Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => by cases hp)
      (fun p hp => by cases hp) (fun p hp => by cases hp),
    Kept.toRel (by rw [h.mem]; exact Kept.refl _), by rw [h.mem]; exact SameOutside.refl _ _,
    fun r b n hb _ i hi hout => ?_, (fun r hr => by cases hr),
    ⟨h.df, g57, by rw [← hg]; exact h.rbp, by rw [← hg]; rfl, by rw [← hg]; rfl, by rw [← hg]; rfl, by rw [← hg]; rfl,
      by rw [← hg]; rfl, σ, h.rt, rfl⟩⟩
  · rw [← hg]
    cases r <;> rfl
  · rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; rw [hlo]; omega
    | 1, hb => cases hb; exact h.resNw
    | 2, hb => cases hb; exact hnwS
  · show (st.data.dmem.get? _).isSome
    rw [h.mem]
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; exact (hfrM i hi).1
    | 1, hb => cases hb; exact (h.res i hi).1
    | 2, hb => cases hb; exact (hslot i hi).1
  · have hro' : r ∉ [2] := hro
    rw [hreg] at hb hb'
    unfold Apart at ap1 ap2 ap12
    match r, r', hb, hb' with
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' | 0, 2, hb, hb' | 1, 0, hb, hb' | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 2, _, _, _ => simp at hro'
  · simp only [ta, mkT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = (ta.envAt k g st.data).base 0 + BitVec.ofInt 64 8
      rw [b0, h.rsp]
      bv_omega
    · show reg st.data .rbp = g 55
      rw [← hg]; rfl
    · show reg st.data .r13 = g 38
      rw [h.r13, ← hg]; rfl
    · show reg st.data .r14 = g 41
      rw [h.r14, ← hg]; rfl
    · show reg st.data .r15 = g 24
      rw [h.r15, ← hg]; rfl
  · have hw0 : ∀ (j o n : Nat) (v : BitVec 64), (tailW m out f)[j]? = some (o, n, v) → ∀ i < n,
        st.data.dmem.get? ((ta.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) :=
      fun j o n v hj i hi => by
        rw [b0, h.mem]
        exact h.words (o, n, v) (List.mem_of_getElem? hj) i hi
    simp only [ta, mkT, pushT, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show st.data.dmem.get? ((ta.envAt k g st.data).base 0 + BitVec.ofNat 64 (608 + i)) = some (Sym.byteOf (g 16) i)
      rw [b0, h.mem, ← hg]
      show _ = some (Sym.byteOf (word m.dmem (rspOf m)) i)
      rw [← addr_add (o := 608) (i := i), BitVec.sub_add_cancel]
      refine get?_of_word (fun j hj => ?_) hi
      have := (hfrM (608 + j) (by omega)).1
      rwa [← addr_add (o := 608) (i := j), BitVec.sub_add_cancel] at this
    · exact hw0 0 600 8 (g 7) (by rw [← hg]; rfl) i hi
    · exact hw0 1 592 8 (g 15) (by rw [← hg]; rfl) i hi
    · exact hw0 2 584 8 (g 14) (by rw [← hg]; rfl) i hi
    · exact hw0 3 576 8 (g 13) (by rw [← hg]; rfl) i hi
    · exact hw0 4 568 8 (g 12) (by rw [← hg]; rfl) i hi
    · exact hw0 5 560 8 (g 1) (by rw [← hg]; rfl) i hi
    · show st.data.dmem.get? ((ta.envAt k g st.data).base 2 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! "free").toBitVec i)
      rw [b2, h.mem, Nat.zero_add]
      exact GotSlots.byte hrt.rtAt.2.2 hfree hi
    · refine (hw0 6 344 8 (reg m .rdi) rfl i hi).trans ?_
      show _ = some (Sym.byteOf ((ta.envAt k g st.data).base 1 + BitVec.ofInt 64 0) i)
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact hw0 7 72 8 (g 40) (by rw [← hg]; rfl) i hi
    · exact hw0 8 48 4 (g 54) (by rw [← hg]; rfl) i hi
  · simp only [ta, mkT, List.mem_singleton] at hp
    subst hp
    show (ta.envAt k g st.data).base 2 = _
    rw [b2]; rfl
  · have hb : (ta.envAt k g st.data).regions[r]? = some (b, n) := hb
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; exact (frame_ok hC (frame_in hC (j := i) hi).1 (frame_in hC (j := i) hi).2).2.2 hout
    | 1, hb => cases hb; exact (h.res i hi).not_out hC hout
    | 2, hb => cases hb; exact (hslot i hi).not_out hC hout

/-! ## The steps -/

/-- The flag's low byte is 0. -/
theorem flag_test {env : Env} (h : low .W8 (env.vars 54) = 0) :
    (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 54)) (.lit 0)).eval env = true := by
  have h := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth] at h
  have h : (env.vars 54).toNat % 2 ^ 8 = 0 := h.trans rfl
  show (low .W8 _ == low .W8 _) = true
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, Sym.bytesOf, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  change (env.vars 54).toNat % 2 ^ 8 % 2 ^ 64 % 2 ^ 8 = 0
  omega

/-- **The parts are freed.** -/
theorem ta_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (h : TailPre k rt S σv σ m out f tot pt pl st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m 608 (Out 608 [] σv S m) (Hp σv m) tb
      (TailG rt σv m out f tot pt.1 pl.1 (σ.live.erase pt)) g st' (rtRel σv.own)) st := by
  obtain ⟨g, hA⟩ := tail_start h
  obtain ⟨hdf, h57, h55, h54, h24, h41, h38, h40, σ1, hrt, hl⟩ := hA.p
  have hstd := h.std rfl h57 hA
  refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wTa ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have hc1 : (!(SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 54)) (.lit 0)).eval (ta.envAt k g st.data)) = true :=
      hc1.1
    rw [flag_test (env := ta.envAt k g st.data) (by show low .W8 (g 54) = 0; rw [h54]; exact h.flag)] at hc1
    cases hc1
  · exact free_held h.ctx h.al hSr hfree hA hstd (no_reg (by decide)) hdf hrt (p := pt.1) (n := pt.2)
      (by rw [hl]; exact h.ptLive) h.ptOwn hm hpc (B := tb) rfl rfl
      ((hm.regs .rdi (.var 41) rfl).trans h41) (σs := []) (lim := [(0, 0, 608)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) rfl rfl fun d2 σ' hdf2 hrt2 hl2 =>
        ⟨hdf2, h57, h55, h54, h24, h41, h38, h40, σ', hrt2, by rw [hl2, hl]⟩

/-- **The result is written, and the places are freed.** -/
theorem tb_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (h : TailPre k rt S σv σ m out f tot pt pl st)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) tb (TailG rt σv m out f tot pt.1 pl.1 (σ.live.erase pt)) g st'
      (rtRel σv.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m 608 (Out 608 [] σv S m) (Hp σv m) tc
      (TailG rt σv m out f tot pt.1 pl.1 ((σ.live.erase pt).erase pl)) g st' (rtRel σv.own)) st' := by
  obtain ⟨hdf, h57, h55, h54, h24, h41, h38, h40, σ1, hrt, hl⟩ := hA.p
  have hstd := h.std rfl h57 hA
  refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wTb ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact absurd ((zero_test (.var 55) hc1.1).mp rfl) h55
  · exact free_held h.ctx h.al hSr hfree hA hstd (no_reg (by decide)) hdf hrt (p := pl.1) (n := pl.2)
      (by rw [hl]; exact (List.mem_erase_of_ne h.ne).mpr h.plLive) h.plOwn hm hpc (B := tc) rfl rfl
      ((hm.regs .rdi (.var 24) rfl).trans h24) (σs := []) (lim := [(0, 0, 608), (1, 0, 24)]) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) rfl rfl fun d2 σ' hdf2 hrt2 hl2 =>
        ⟨hdf2, h57, h55, h54, h24, h41, h38, h40, σ', hrt2, by rw [hl2, hl]⟩

/-- **The return**, from the start `m` of the tail: the result is the vector at `out`, and the runtime's live blocks are
`l`. -/
structure TailRet (rt : Runtime) (S : Nat) (σv : RtState) (m : MachineData) (out : BitVec 64) (tot : Nat)
    (l : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  saved : SavedRel (rtRel σv.own) m st.data
  df : st.data.df = false
  same : SameOutside m.dmem st.data.dmem (fun a => σv.own a ∨ scratch m S a ∨ InRange (reg m .rdi) 24 a ∨
    InRegions [] a ∨ (m.dmem.get? a).isNone)
  cap : UsizeAt st.data.dmem (reg m .rdi) tot
  ptr : UsizeAt st.data.dmem (off (reg m .rdi) 8) out.toNat
  len : UsizeAt st.data.dmem (off (reg m .rdi) 16) tot
  rt : ∃ σ, RtOk rt σv m σ st.data ∧ σ.live = l

/-- **The pops and the return.** -/
theorem tc_step (hp : Placed code k) (h : TailPre k rt S σv σ m out f tot pt pl st) (htot : tot < 2 ^ 64)
    {l : List (BitVec 64 × Nat)}
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) tc (TailG rt σv m out f tot pt.1 pl.1 l) g st' (rtRel σv.own)) :
    Eventually (step1 Host.exe) (TailRet rt S σv m out tot l) st' := by
  have hC := h.ctx
  obtain ⟨hdf, h57, -, -, -, -, h38, h40, σ1, hrt, hl⟩ := hA.p
  have hstd := h.std rfl h57 hA
  refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wTc ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hex : exitOk 608 tc.toCut wTc.S0 (.var 16) [(0, 0, 608), (1, 0, 24)] = true := by decide +kernel
  have hw : writesWithin wTc.S0 [(0, 0, 608), (1, 0, 24)] = true := by decide +kernel
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  have hr : tc.regions g = [(g 17, 616), (g 5, 24), (g 57, 8)] := tail_regions rfl
  have h5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
  have hr1 : (tc.envAt k g st'.data).regions[1]? = some (reg m .rdi, 24) := by
    show (tc.regions g)[1]? = _
    rw [hr, h5]; rfl
  have hto : (BitVec.ofNat 64 tot).toNat = tot := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot]
  have w0 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 1) (o := 0) (v := .var 38)
    (by simp [tc, mkT, pushT]) hr1 (by decide) (by decide +kernel)
  have w8 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 1) (o := 8) (v := .var 40)
    (by simp [tc, mkT, pushT]) hr1 (by decide) (by decide +kernel)
  have w16 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 1) (o := 16) (v := .var 38)
    (by simp [tc, mkT, pushT]) hr1 (by decide) (by decide +kernel)
  rw [show (Sym.var 38).eval (tc.envAt k g st'.data) = g 38 from rfl, h38, hto] at w0 w16
  rw [show (Sym.var 40).eval (tc.envAt k g st'.data) = g 40 from rfl, h40] at w8
  rw [BitVec.add_zero] at w0
  refine .done _ ⟨e1, e2, e3, (df_leaf hm).trans hdf,
    exit_frame (R := InRange (reg m .rdi) 24) hC hA hstd (fun r hr b z hb j hj => ?_)
      (lim := [(0, 0, 608), (1, 0, 24)]) (by decide +kernel) e4, w0, w8, w16, σ1,
    rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt fun r hr b z h => ?_, hl⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [show (tc.regions g)[1]? = some (reg m .rdi, 24) from hr1] at hb
    cases hb
    exact inRange_lt hj
  · rw [show (tc.envAt k g st'.data).regions[r]? = none from no_reg (by decide) r hr] at h
    cases h

/-- **The tail**: from 1528 to the return, with the parts and the places freed. -/
theorem tail_run (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S) (htot : tot < 2 ^ 64)
    (h : TailPre k rt S σv σ m out f tot pt pl st) :
    Eventually (step1 Host.exe) (TailRet rt S σv m out tot ((σ.live.erase pt).erase pl)) st :=
  (ta_step hp hfree hSr h).bind fun _ ⟨_, h1⟩ => (tb_step hp hfree hSr h h1).bind fun _ ⟨_, h2⟩ => tc_step hp h htot h2

end

end

end ProverAsm.Commit.X64.Rows
