module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.InvDef
public import ProverAsm.Runtime.FinishSiteTail
public import ProverX64V3Clmul.Hints.New.CopyDef

/-!
# Part of `Frame` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame`:
`win_wable`, `win_apart`, `win_stack`, `frame_noWrap`, `win_add`, `win_apart_ret`, `win_toNat`, `win_noWrap`, `win_not_tab`, `tab_safe`, `stk_le`, `gpow_copy`, `live_not_tab`, `off_lt`, `tab_noWrap`, `off_stk`, `win_notCallee`, `tab_obj`, `win_apart_tab`, `ma_obj`, `gpow_call`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverAsm.Commit.X64 (InRange.exists)

public section

theorem stk_le {r s F N : Nat} (h1 : s + F ≤ r) (hr : r < N) : r - (s + F) + (s + F) ≤ N := by
  omega

theorem off_lt {r s F W o N : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) (hr : r < N)
    (ho : o < 2440) : r - 2440 + o < N := by
  omega

theorem off_stk {r s F W o : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) (ho : o < 2440) :
    r - (s + F) ≤ r - 2440 + o ∧ r - 2440 + o < r - (s + F) + (s + F) := by
  omega

variable [Host] {c : Ctx} {σ σ1 σ2 : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d1 : DataMem}

theorem frame_noWrap (hL : Layout c) : NoWrap (c.R - 8#64) 2456 :=
  hL.noWrap (c.R - 8#64, 2456) List.mem_cons_self

/-- `R + o` as a number. -/
theorem win_toNat (hL : Layout c) {o : Nat} (ho : o < 2448) :
    (c.R + BitVec.ofNat 64 o).toNat = (c.R - 8#64).toNat + (o + 8) := by
  rw [← Merge.frame_add c o]
  exact Merge.win_toNat (frame_noWrap hL) (by omega)

theorem win_add (c : Ctx) (a i : Nat) :
    c.R + BitVec.ofNat 64 a + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (a + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem win_noWrap (hL : Layout c) {a n : Nat} (hn : 0 < n) (han : a + n ≤ 2448) :
    NoWrap (c.R + BitVec.ofNat 64 a) n := by
  rw [← Merge.frame_add c a]
  exact Merge.noWrap_win (frame_noWrap hL) hn (by omega)

/-- Two windows of the frame. -/
theorem win_apart (hL : Layout c) {a n b k : Nat} (hn : 0 < n) (hk : 0 < k) (han : a + n ≤ 2448)
    (hbk : b + k ≤ 2448) (h : a + n ≤ b ∨ b + k ≤ a) :
    Apart (c.R + BitVec.ofNat 64 a) n (c.R + BitVec.ofNat 64 b) k := by
  unfold Apart
  rw [win_toNat hL (show a < 2448 by omega), win_toNat hL (show b < 2448 by omega)]
  omega

/-- A window and the return address's slot. -/
theorem win_apart_ret (hL : Layout c) {a n : Nat} (hn : 0 < n) (han : a + n ≤ 2448) :
    Apart (c.R + BitVec.ofNat 64 a) n (c.R - 8#64) 8 := by
  unfold Apart
  rw [win_toNat hL (show a < 2448 by omega)]
  omega

/-- A window on the call's stack. -/
theorem win_stack (hso : Sofar c σ lv tb d) {a n : Nat} (han : a + n ≤ 2448) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 a) n p) : scratchRet c.m0 (c.S + segRunFrame) p :=
  hso.frame_stack (frame_win_in han hp)

/-- A window's bytes are the call's to write. -/
theorem win_wable (hso : Sofar c σ lv tb d) {a n : Nat} (han : a + n ≤ 2440) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 a) n p) (lv' : List Region) : Wable c lv' p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  refine .inl ?_
  obtain ⟨hsb, -, hR, h1, -⟩ := hso.toNats
  have hr := (rspOf c.m0).isLt
  have hn := segRunFrame_eq
  have hnw : NoWrap c.sb (c.S + segRunFrame) := by
    unfold NoWrap
    rw [hsb]
    exact stk_le h1 hr
  have hai : c.R.toNat + (a + i) < 2 ^ 64 := by
    rw [hR]
    exact off_lt hn h1 hr (show a + i < 2440 by omega)
  show InRange c.sb (c.S + segRunFrame) _
  rw [win_add, ProverX64V3Clmul.Runtime.inRange_iff hnw, hsb, ownToNat_add hai, hR]
  exact off_stk hn h1 (show a + i < 2440 by omega)

/-- A window is off a callee's stack from RSP `R - 8`. -/
theorem win_notCallee {m : MachineData} (hso : Sofar c σ lv tb d)
    (hrsp : rspOf m = c.R - 8#64) {a n : Nat} (han : a + n ≤ 2448) {p : BitVec 64}
    (hp : InRange (c.R + BitVec.ofNat 64 a) n p) : ¬ scratch m (c.S + WalkMem.walkFrame) p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [win_add]
  exact fun hs ↦ frame_notCallee hso hrsp (show a + i < 2448 by omega) (scratchRet_of_scratch hs)

theorem tab_obj {p : BitVec 64} (hp : InTab c p) :
    InRange c.ma WalkMem.memBytes p :=
  ProverX64V3Clmul.Hints.inRange_sub (o := 48) (by decide) hp

theorem ma_obj (c : Ctx) : (c.ma, WalkMem.memBytes) ∈ objRegions c :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- The table's bytes are safe. -/
theorem tab_safe (hL : Layout c) (hso : Sofar c σ lv tb d) {p : BitVec 64} (hp : InTab c p) :
    Safe c σ d p :=
  hso.obj_safe hL (ma_obj c) (tab_obj hp)

/-- The table's bytes are none of a window's. -/
theorem win_not_tab (hL : Layout c) (hso : Sofar c σ lv tb d) {a n : Nat} (han : a + n ≤ 2448)
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 a) n p) : ¬ InTab c p := fun ht ↦
  (tab_safe hL hso ht).2 (win_stack hso han hp)

/-- The table and a window. -/
theorem win_apart_tab (hL : Layout c) {a n : Nat} (hn : 0 < n) (han : a + n ≤ 2448) :
    Apart (c.R + BitVec.ofNat 64 a) n (c.ma + 48#64) 648 := by
  have h : Apart (c.R - 8#64) 2456 c.ma 768 :=
    hL.apart 0 3 (c.R - 8#64, 2456) (c.ma, 768) (by decide) (by decide) rfl rfl
  have hma : NoWrap c.ma 768 := hL.objs_noWrap _ (ma_obj c)
  rw [← Merge.frame_add c a]
  exact Merge.apart_win (frame_noWrap hL) hn (by omega)
    (Merge.apart_swap (Merge.apart_win (off := 48) hma (by decide) (by decide)
      (Merge.apart_swap h)))

theorem tab_noWrap (hL : Layout c) : NoWrap (c.ma + 48#64) 648 :=
  Merge.noWrap_win (x := c.ma) (n := 768) (off := 48) (hL.objs_noWrap _ (ma_obj c)) (by decide)
    (by decide)

/-- **A block live is off the table.** -/
theorem live_not_tab (hL : Layout c) (hso : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬ InTab c p := fun ht ↦
  ProverAsm.Commit.X64.not_inRange_of_apart' (hso.objsLive _ (ma_obj c) x hx)
    (hL.objs_noWrap _ (ma_obj c)) (hso.apart.2.2 x hx).2.1 (tab_obj ht) hp

section
variable {gh : GPowHdr} {t : GPow}

/-- **A `GPow` in the frame across a callee.** -/
theorem gpow_call {o : Nat} {m1 m2 : MachineData}
    (h : GPowAt m1.dmem (c.R + BitVec.ofNat 64 o) gh t) (ho : o + 648 ≤ 2448)
    (hlv : ∀ b ∈ gh.blocks t, b ∈ σ1.live) (hso : Sofar c σ1 lv tb m1.dmem)
    (hrsp : rspOf m1 = c.R - 8#64) {G Rel : BitVec 64 → Prop}
    (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ1 σ2 G Rel m1 m2)
    (hG : ∀ i < 648, ¬ G (c.R + BitVec.ofNat 64 (o + i)))
    (hGb : ∀ b ∈ gh.blocks t, ∀ p, InRange b.1 b.2 p → ¬ G p) :
    GPowAt m2.dmem (c.R + BitVec.ofNat 64 o) gh t :=
  ProverX64V3Clmul.Hints.GPowAt.of_agree h fun p hp ↦
    hp.elim (fun hp ↦ call_win hso hrsp hpost ho hG hp) fun hp ↦ by
      obtain ⟨b, hb, hin⟩ := hp
      exact call_safe hrsp hpost (hso.live_safe (hlv b hb) hin) (hGb b hb p hin)

/-- **A `GPow` copied by a callee** (`memcpy`, its result the destination's `648` bytes), its
blocks live and off the destination. -/
theorem gpow_copy {a a' : BitVec 64} {m1 m2 : MachineData} (h : GPowAt m1.dmem a gh t)
    (hm : Mapped m1.dmem a 648) (hlv : ∀ b ∈ gh.blocks t, b ∈ σ1.live)
    (hso : Sofar c σ1 lv tb m1.dmem) (hrsp : rspOf m1 = c.R - 8#64)
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ1 σ2 (InRange a' 648) m1 m2)
    (hG : ∀ b ∈ gh.blocks t, ∀ p, InRange b.1 b.2 p → ¬ InRange a' 648 p)
    (hcp : ∀ j < 648, m2.dmem.get? (a' + BitVec.ofNat 64 j) =
      m1.dmem.get? (a + BitVec.ofNat 64 j)) : GPowAt m2.dmem a' gh t := by
  refine ProverX64V3Clmul.Hints.NewProof.GPowAt.of_copy h (fun i hi ↦ ?_) fun p hp ↦ ?_
  · have hi' : i < 648 := by
      simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi
    rw [hcp i hi']
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i hi')
    rw [hv]
    rfl
  · obtain ⟨b, hb, hin⟩ := hp
    exact call_safe hrsp hpost (hso.live_safe (hlv b hb) hin) (hG b hb p hin)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
