module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvLinkPut
public import ProverX64V3Clmul.DropGlue.Contract

/-!
# The merge's events in `segments::run` (x86-64): the exits after an error

`Mem::conflict` and a failed `Mem::spread` leave an `ExecError` at `R + 1024`, which owns a block `eb` (or none). Three
ways lead from it to the failure's exit (`4339`), `eb` given back:

- `putSpreadErr`: a `Put`'s spread (`3152`): the error copied to `R + 528` and dropped;
- `putConflictErr`: a `Put`'s conflict (`3394`): the error copied to `R + 528` in two parts (`4781`) and dropped;
- `linkErr`: a link's error (`3383`), its parts in RAX (the capacity) and the words `496` (the pointer) and `284` (the
  tag), its block freed (`4364`). `EvM.errParts`: the parts, from the calls' returns.

`copies`: a walk's writes that copy bytes of the frame.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (GlueSpecH execResultFree vecFree ptrOf)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (mem_eraseAll)
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt faultBytes)

@[expose] public section

/-- **The callees that give an error's block back**: `free`, and the drop of a `Result<(), ExecError>`. -/
structure EvDrops [Host] (c : Ctx) : Prop where
  free : FreeSpec c.rt (c.S + walkFrame)
  drop : GlueSpecH ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.entryLabel 48 (fun _ _ ↦ True) execResultFree
    (fun _ _ ↦ []) c.rt (c.S + walkFrame)

/-- **The writes `ws` copy** the `n` bytes at `s` of region `0` to `t`. -/
def copies (ws : List Write) (t s n : Nat) : Bool := (List.range n).all fun i ↦
  match findWrite 0 (t + i) ws with
  | some (.load 0 o k, j) => decide (j < k ∧ k ≤ 8 ∧ o + j = s + i ∧ s + i < 2456)
  | _ => false

end

public section

/-! ## Copies of the frame's bytes -/

section
variable [Host] {c : Ctx} {E : Env} {S : SState} {m : MachineData}

/-- **A byte of the frame a leaf writes.** -/
theorem written_byte (hm : Match E S m) (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {o j : Nat} {x : Sym}
    (hw : findWrite 0 (o + 8) S.mem = some (x, j)) (ho : o + 8 < 2456) :
    m.dmem.get? (c.R + BitVec.ofNat 64 o) = some (Sym.byteOf (x.eval E) j) := by
  rw [← frame_add, hm.mem 0 _ _ h0 (o + 8) ho]
  unfold memByte
  rw [hw]

/-- **A byte of a load of the frame.** -/
theorem frame_byteOf (h0 : E.regions[0]? = some (c.R - 8#64, 2456))
    (hmap : ∀ i < 2456, (E.mem0.get? (c.R - 8#64 + BitVec.ofNat 64 i)).isSome) {o k j : Nat} (hj : j < k) (hk : k ≤ 8)
    (ho : o + 8 + j < 2456) :
    some (Sym.byteOf (E.load 0 (o + 8) k) j) = E.mem0.get? (c.R + BitVec.ofNat 64 (o + j)) := by
  rw [byteOf_load hj hk, Env.base_eq h0, ← frame_add, show o + j + 8 = o + 8 + j by omega]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap _ ho)
  rw [hb]
  rfl

/-- **A leaf that copies bytes of the frame.** -/
theorem copies_get (hm : Match E S m) (h0 : E.regions[0]? = some (c.R - 8#64, 2456))
    (hmap : ∀ i < 2456, (E.mem0.get? (c.R - 8#64 + BitVec.ofNat 64 i)).isSome) {t s n : Nat}
    (hc : copies S.mem (t + 8) (s + 8) n = true) (ht : t + 8 + n ≤ 2456) {i : Nat} (hi : i < n) :
    m.dmem.get? (c.R + BitVec.ofNat 64 (t + i)) = E.mem0.get? (c.R + BitVec.ofNat 64 (s + i)) := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  split at h
  · rename_i o k j he
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
    rw [← frame_add, show t + i + 8 = t + 8 + i by omega, hm.mem 0 _ _ h0 (t + 8 + i) (by omega)]
    unfold memByte
    rw [he]
    show some (Sym.byteOf (E.load 0 o k) j) = _
    rw [byteOf_load h1 h2, Env.base_eq h0, h3, ← frame_add, show s + i + 8 = s + 8 + i by omega]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap _ h4)
    rw [hb]
    rfl
  · cases h

omit [Host] in
/-- The low byte of a byte extended and cut again. -/
theorem byteOf_zext8 (x : BitVec 64) :
    Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 x)) 0 = Sym.byteOf x 0 := by
  rw [byteOf_mod, byteOf_mod x]
  congr 1
  show (((((x.setWidth 8).setWidth 32).setWidth 64).setWidth 8).setWidth 64).toNat / 2 ^ (8 * 0) % 256 =
    x.toNat / 2 ^ (8 * 0) % 256
  simp only [BitVec.toNat_setWidth]
  omega

end

/-! ## The error -/

section
variable {d d' : DataMem} {out out' : BitVec 64} {f : Nat → Option UInt8} {pc : Nat} {eb : List Region}

/-- **An error copied elsewhere.** -/
theorem newErr_copy (h : NewErrAt d out f pc eb)
    (hc : ∀ i < 104, d'.get? (out' + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    NewErrAt d' out' f pc eb := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, h6⟩ := h
  have mv : ∀ {o n v : Nat}, o + n ≤ 104 → WordAt d (out + BitVec.ofNat 64 o) n v →
      WordAt d' (out' + BitVec.ofNat 64 o) n v := fun {o n v} ho hw ↦ by
    have e : ∀ i < n, d'.get? (out' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (out + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc _ (by omega)
    refine ⟨fun i hi ↦ by rw [e i hi]; exact hw.1 i hi, Eq.trans ?_ hw.2⟩
    unfold wordOf
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [e i (List.mem_range.mp hi)]
  have h1' : WordAt d' out' 8 cap := by
    have h := mv (o := 0) (n := 8) (v := cap) (by decide) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact h1)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact ⟨cap, ptr, h1', h2, mv (o := 8) (by decide) h3, h4,
    fun i hi ↦ (hc (24 + i) (by unfold faultBytes at hi; omega)).trans (h5 i hi), mv (o := 96) (by decide) h6⟩

/-- The fault's tag, `0`. -/
theorem newErr_tag (h : NewErrAt d out f pc eb) (hf : ∀ i < 4, f i = some 0) : WordAt d (out + 24#64) 4 0 := by
  obtain ⟨-, -, -, -, -, -, h5, -⟩ := h
  have hz : ∀ i < 4, d.get? (out + 24#64 + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
    exact (h5 i (by unfold faultBytes; omega)).trans (hf i hi)
  refine ⟨fun i hi ↦ by rw [hz i hi]; rfl, ?_⟩
  unfold wordOf
  refine (congrArg List.sum (List.map_congr_left (g := fun _ ↦ 0) fun i hi ↦ ?_)).trans rfl
  rw [hz i (List.mem_range.mp hi)]
  exact Nat.zero_mul _

/-- **What the drop of the error frees**: its block. -/
theorem execFree_err (h : NewErrAt d out f pc eb) (hf : ∀ i < 4, f i = some 0) :
    execResultFree d out = eb.map (·.1) := by
  have ht : wordOf d (out + 24#64) 4 = 0 := (newErr_tag h hf).2
  obtain ⟨cap, ptr, h1, h2, h3, h4, -, -⟩ := h
  have e0 : fieldOf d out 0 = cap := by
    unfold fieldOf
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact h1.2
  have e1 : ptrOf d out 1 = BitVec.ofNat 64 ptr := congrArg (BitVec.ofNat 64) h3.2
  have hne : cap ≠ 2 ^ 64 - 1 := by omega
  rcases h4 with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩
  · simp [execResultFree, vecFree, e0, ht]
  · simp only [execResultFree, vecFree, e0, e1, ht]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (0 = 5))), List.append_nil]
    rfl

/-- An error's capacity is no `-1`. -/
theorem capNe {cap : Nat} (h : cap < 2 ^ 63) : BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 18446744073709551615 :=
  fun e ↦ by
    have := ofNat64_inj (by omega) (by decide) e
    omega

end

/-- **A 64-bit equality test.** -/
theorem cond_eq64 [Host] {E : Env} {x y : Sym} {b : Bool} (h : (SBool.cmp .eq .W64 x y).eval E = b) :
    x.eval E = y.eval E ↔ b = true := by
  subst h
  show _ ↔ (low .W64 (x.eval E) == low .W64 (y.eval E)) = true
  rw [beq_iff_eq, low_W64, low_W64]

/-! ## The callees -/

section
variable [Host] {c : Ctx} {σ : RtState} {lv eb : List Region} {tb : Option GPowHdr} {m : MachineData}

/-- **The drop of the error at `R + 528`.** -/
theorem AtFree.drop (hL : Layout c) (D : EvDrops c) (h : AtFree c σ lv eb tb m) (hdi : reg m .rdi = c.R + BitVec.ofNat 64 528)
    {f : Nat → Option UInt8} {pc : Nat} (he : NewErrAt m.dmem (c.R + BitVec.ofNat 64 528) f pc eb)
    (hf : ∀ i < 4, f i = some 0) :
    FreeRun c σ eb ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.entryLabel m := by
  obtain ⟨o1, o2, o3, o4, -⟩ := slot_outOk (o := 528) (n := 48) h.sofar h.rsp (by decide)
  have hbσ : ∀ b ∈ eb, b ∈ σ.live := fun b hb ↦ h.sofar.live_of_lv (h.sub b hb)
  have hnot : ∀ {q}, scratchRet m (c.S + walkFrame) q → scratchRet c.m0 (c.S + segRunFrame) q := fun hq ↦
    scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet h.rsp hq))
  have hnd : eb.Nodup := by
    obtain ⟨_, _, -, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩, -⟩ := he
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  refine (D.drop σ eb m ⟨trivial, ?_⟩).mono fun st' ⟨h1, h2, ⟨σ', hp, hl, hd⟩, hh⟩ ↦
    ⟨h1, h2, hd, σ', hp, fun b ↦ ?_, hh⟩
  · rw [hdi]
    refine ⟨h.sofar.rtPre_callee h.rsp, h.sofar.callRule hL h.rsp h.df, fun q hq ↦ ?_, fun q hq ↦ ?_, (execFree_err he hf).symm, hnd,
      fun b hb ↦ ⟨hbσ b hb, (h.sofar.apart.2.2 b (hbσ b hb)).2.2.2.2.1⟩, fun b hb i hi ↦ ?_,
      fun r hr ↦ absurd hr List.not_mem_nil⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨o1, o2, fun i hi ↦ ⟨o3 _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩, fun hs ↦
        h.sofar.not_callStk (inRange_off (show 528 + i < 2448 by
          have : i < 48 := hi
          omega)) (c.callStk_of_scratchRet h.rsp hs)⟩⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact o4
    · have hs := h.sofar.live_safe (hbσ b hb) (inRange_off0 hi)
      refine ⟨fun q hq hin ↦ ?_, fun hq ↦ hs.2 (hnot hq)⟩
      obtain rfl := List.mem_singleton.mp hq
      exact hs.2 (scratchRet_of_scratch (slot_scratch h.sofar (by decide : 528 + 48 ≤ 2440) hin))
  · rw [hl]
    constructor
    · exact fun hx ↦ .inl ⟨(Ends.eraseAll_sublist eb σ.live).subset hx, fun hb ↦
        Ends.not_mem_eraseAll (List.nodup_iff_count_le_one.mp (nodup_live h.sofar.apart) b) hb hx⟩
    · rintro (⟨hx, hb⟩ | hx)
      · exact mem_eraseAll hx hb
      · exact absurd hx List.not_mem_nil

/-- **`free` of the error's block.** -/
theorem AtFree.free (hL : Layout c) (D : EvDrops c) {b : Region} (h : AtFree c σ lv [b] tb m) (hdi : reg m .rdi = b.1) :
    FreeRun c σ [b] "free" m := by
  have hbσ : b ∈ σ.live := h.sofar.live_of_lv (h.sub b (List.mem_singleton_self _))
  obtain ⟨b1, b2, b3, -⟩ := h.sofar.apart.2.2 b hbσ
  refine (D.free σ b.2 m ⟨⟨h.sofar.rtPre_callee h.rsp, .inr ?_⟩, h.sofar.callRule hL h.rsp h.df⟩).mono fun st' ⟨h1, h2, ⟨σ', hc, hh⟩, hd⟩ ↦ ?_
  · rw [hdi]
    exact ⟨hbσ, b1, b2, fun i hi hs ↦ (h.sofar.live_safe hbσ (inRange_off0 hi)).2
      (scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet h.rsp hs)))⟩
  rcases hc with ⟨h0, -⟩ | ⟨-, hp, hl⟩
  · rw [hdi] at h0
    exact absurd h0 b3
  rw [hdi] at hp hl
  have e : InRange b.1 b.2 = InRegions [b] := funext fun q ↦ propext
    ⟨fun h ↦ ⟨b, List.mem_singleton_self b, h⟩, fun ⟨r, hr, h⟩ ↦ List.mem_singleton.mp hr ▸ h⟩
  rw [e] at hp
  refine ⟨h1, h2, hd, σ', hp, fun x ↦ ?_, hh⟩
  rw [hl, (nodup_live h.sofar.apart).mem_erase_iff]
  constructor
  · exact fun ⟨n1, n2⟩ ↦ .inl ⟨n2, fun hx ↦ n1 (List.mem_singleton.mp hx)⟩
  · rintro (⟨n1, n2⟩ | hx)
    · exact ⟨fun e ↦ n2 (List.mem_singleton.mpr e), n1⟩
    · exact absurd hx List.not_mem_nil

end

/-! ## The exits -/

variable [Host] {F : EvFix} {A : Cut2} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st : MachineState}
  {v : Event} {eb : List Region}

/-- The frame's region at a cut. -/
theorem EvM.reg0 [ObPin] (h : EvM F A eb l m mo g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) :
    (A.envAt F.c.k g st.data).regions[0]? = some (F.c.R - 8#64, 2456) := by
  show (A.regions g)[0]? = _
  rw [regions_of h.base hrs]
  rfl

/-- The frame is data memory. -/
theorem EvM.frameMapped [ObPin] (h : EvM F A eb l m mo g st) :
    ∀ i < 2456, (st.data.dmem.get? (F.c.R - 8#64 + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨_, _, _, hE⟩ := h.ev
  exact fun i hi ↦ hE.env.objs.2.1 i hi

/-- **A `Put` whose `Mem::spread` failed**, from its return (`3152`): the error dropped, the failure's exit. -/
theorem putSpreadErr [ObPin] (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evB 3152 3166) eb (v :: l) m mo g st) (he : ErrRes F.c st.data.dmem eb)
    (hno : EvAll F fun sk ↦ replay sk m v = none) {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨f, pc, he, hf⟩ := he
  have h0 := h.reg0 (rest := []) rfl
  obtain ⟨cap, _, hcap, hlt, -⟩ := id he
  have eC : (Sym.load 0 1032 8).eval ((evB 3152 3166).envAt F.c.k g st.data) = BitVec.ofNat 64 cap :=
    frame_load (Env.base_eq h0) (o := 1024) hcap
  refine At2.walkB hp h.at2 wB3152 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_,
    trivial⟩
  · exact absurd (eC.symm.trans ((cond_eq64 hc1.1).mpr rfl)) (capNe hlt)
  obtain ⟨-, rbx, rdi, rsp, -, -, -, rmem, hws⟩ := wB3152_f1
  have hcp : copies wB3152.S1.mem (528 + 8) (1024 + 8) 104 = true := by
    rw [rmem]
    decide +kernel
  have he1 : NewErrAt st1.data.dmem (F.c.R + BitVec.ofNat 64 528) f pc eb := newErr_copy he fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (1024#64 : BitVec 64) = BitVec.ofNat 64 1024 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copies_get hm1 h0 h.frameMapped hcp (by decide) hi
  have hdi : reg st1.data .rdi = F.c.R + BitVec.ofNat 64 528 :=
    ((hm1.regs .rdi _ rdi).trans (eval_ptr h0 536)).trans (frame_add F.c 528)
  refine h.freeCall hL hK hm1 hws rsp hpc1 (B := evJ 3166) rfl rfl rfl (bd := evAligned) rfl (evAligned_ok hL h.base)
    (fun hA ↦ ⟨(sc_at hA rfl).1, sc_saved hA rfl hL⟩) wB3152_1_3166.1 wB3152_1_3166.2
    (fun hat ↦ hat.drop hL D hdi he1 hf) fun st2 h2 hsv _ ↦ ?_
  have hbx : reg st2.data .rbx = BitVec.ofNat 64 cap := ((hsv .rbx rfl).trans (hm1.regs .rbx _ rbx)).trans eC
  obtain ⟨-, -, -, -, -, -, hw3⟩ := wJ3166_f0
  refine At2.walkB hp h2.at2 wJ3166 ⟨trivial, trivial, trivial⟩ ⟨fun st3 ⟨_, hc3, _⟩ ↦ ?_, fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_,
    trivial⟩
  · exact absurd (hbx.symm.trans ((cond_eq64 hc3.1).mpr rfl)) (capNe hlt)
  · exact kF _ _ (h2.toFail hL hno (rest := []) rfl hm3 hw3 hpc3 wJ3166_0_4339.1 wJ3166_0_4339.2)

/-- **A `Put` whose cell held another word**, from `Mem::conflict`'s return (`3394`): the error dropped, the failure's
exit. -/
theorem putConflictErr [ObPin] (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evJ 3394) eb (v :: l) m mo g st) (he : ErrRes F.c st.data.dmem eb)
    (hno : EvAll F fun sk ↦ replay sk m v = none) {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨f, pc, he, hf⟩ := he
  have h0 := h.reg0 (rest := []) rfl
  obtain ⟨cap, _, hcap, hlt, -⟩ := id he
  have eC : (Sym.load 0 1032 8).eval ((evJ 3394).envAt F.c.k g st.data) = BitVec.ofNat 64 cap :=
    frame_load (Env.base_eq h0) (o := 1024) hcap
  refine At2.walkB hp h.at2 wJ3394 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_,
    fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · exact absurd (eC.symm.trans ((cond_eq64 hc1.2.1).mpr rfl)) (capNe hlt)
  · exact absurd (eC.symm.trans ((cond_eq64 hc1.2.1).mpr rfl)) (capNe hlt)
  obtain ⟨rax, rcx, -, -, -, -, -, -, rmem, hws⟩ := wJ3394_f1
  have hcp : copies wJ3394.S1.mem (800 + 8) (1033 + 8) 95 = true := by
    rw [rmem]
    decide +kernel
  have h1 := h.toBlock (i := 4781) (r := 4794) hL (rest := []) rfl hm1 hws hpc1 wJ3394_1_4781.1 wJ3394_1_4781.2
  have h1r := h1.reg0 (rest := []) rfl
  refine At2.walkB hp h1.at2 wB4781 ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨-, qdi, qsp, -, -, -, -, qmem, hw2⟩ := wB4781_f0
  have hcp2 : copies wB4781.S0.mem (537 + 8) (800 + 8) 95 = true := by
    rw [qmem]
    decide +kernel
  have hwc : ∀ i < 8, findWrite 0 (528 + i + 8) wB4781.S0.mem = some (.reg .rcx, i) := by
    rw [qmem]
    decide +kernel
  have hwa : findWrite 0 (536 + 8) wB4781.S0.mem = some (.un .trunc .W8 (.reg .rax), 0) := by
    rw [qmem]
    decide +kernel
  have he2 : NewErrAt st2.data.dmem (F.c.R + BitVec.ofNat 64 528) f pc eb := newErr_copy he fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (1024#64 : BitVec 64) = BitVec.ofNat 64 1024 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases Nat.lt_trichotomy i 8 with hi8 | rfl | hi8
    · rw [written_byte hm2 h1r (hwc i hi8) (by omega)]
      show some (Sym.byteOf (reg st1.data .rcx) i) = _
      rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ rcx]
      exact frame_byteOf h0 h.frameMapped (o := 1024) hi8 (Nat.le_refl 8) (by omega)
    · rw [show 528 + 8 = 536 from rfl, written_byte hm2 h1r hwa (by decide)]
      show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st1.data .rax)) 0) = _
      rw [show reg st1.data .rax = _ from hm1.regs .rax _ rax]
      show some (Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 _)) 0) = _
      rw [byteOf_zext8]
      exact frame_byteOf h0 h.frameMapped (o := 1032) (k := 1) (j := 0) (by decide) (by decide) (by decide)
    · have e1 := copies_get hm2 h1r h1.frameMapped hcp2 (by decide) (show i - 9 < 95 by omega)
      have e2 := copies_get hm1 h0 h.frameMapped hcp (by decide) (show i - 9 < 95 by omega)
      rw [show 537 + (i - 9) = 528 + i by omega] at e1
      rw [show 1033 + (i - 9) = 1024 + i by omega] at e2
      exact e1.trans e2
  have hdi : reg st2.data .rdi = F.c.R + BitVec.ofNat 64 528 :=
    ((hm2.regs .rdi _ qdi).trans (eval_ptr h1r 536)).trans (frame_add F.c 528)
  refine h1.freeCall hL hK hm2 hw2 qsp hpc2 (B := evJ 4794) rfl rfl rfl (bd := evAligned) rfl (evAligned_ok hL h1.base)
    (fun hA ↦ ⟨(sc_at hA rfl).1, sc_saved hA rfl hL⟩) wB4781_0_4794.1 wB4781_0_4794.2
    (fun hat ↦ hat.drop hL D hdi he2 hf) fun st3 h3 _ _ ↦ ?_
  obtain ⟨-, -, -, -, -, -, hw3⟩ := wJ4794_f0
  exact At2.walkB hp h3.at2 wJ4794 ⟨trivial, trivial⟩ ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦
    kF _ _ (h3.toFail hL hno (rest := []) rfl hm4 hw3 hpc4 wJ4794_0_4339.1 wJ4794_0_4339.2), trivial⟩

/-- **The parts of a link's error** at its join (`3383`): the capacity in RAX, the pointer at `R + 496`, the tag at
`R + 284`. -/
@[expose] def LinkErr (c : Ctx) (eb : List Region) (m : MachineData) : Prop :=
  ∃ cap ptr : Nat, reg m .rax = BitVec.ofNat 64 cap ∧ cap < 2 ^ 63 ∧
    ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(BitVec.ofNat 64 ptr, cap)])) ∧
    WordAt m.dmem (c.R + BitVec.ofNat 64 496) 8 ptr ∧ WordAt m.dmem (c.R + BitVec.ofNat 64 284) 4 0

/-- **A link's error in its parts**, across a leaf of the calls' returns. -/
theorem EvM.errParts [ObPin] (h : EvM F A eb l m mo g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (he : ErrRes F.c st.data.dmem eb) {S : SState} {m' : MachineData}
    (hm : Match (A.envAt F.c.k g st.data) S m') (hax : S.reg .rax = some (.load 0 1032 8)) {ws : List Write}
    (hmem : S.mem = ws) (hws : writesWords ws (wsOf ws) = true) (i1 : (⟨0, 504, 8, .load 0 1040 8⟩ : Write) ∈ ws)
    (i2 : (⟨0, 292, 4, .load 0 1056 4⟩ : Write) ∈ ws) : LinkErr F.c eb m' := by
  obtain ⟨f, pc, he, hf⟩ := he
  have ht := newErr_tag he hf
  obtain ⟨cap, ptr, hcap, hlt, hptr, heb, -⟩ := he
  have h0 := h.reg0 hrs
  have hb0 := Env.base_eq h0
  have at' : ∀ o : Nat, F.c.R + 1024#64 + BitVec.ofNat 64 o = F.c.R + BitVec.ofNat 64 (1024 + o) := fun o ↦ by
    rw [BitVec.add_assoc, show (1024#64 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, ← BitVec.ofNat_add]
  exact ⟨cap, ptr, (hm.regs .rax _ hax).trans (frame_load hb0 (o := 1024) hcap), hlt, heb,
    frame_written hm h0 hmem hws i1 (by decide) (frame_load hb0 (o := 1032) (at' 8 ▸ hptr)) (wordAt8_lt hptr)
      ((wordAt8_lt hptr).trans_eq (by norm_num)),
    frame_written hm h0 hmem hws i2 (by decide) (frame_loadK hb0 (o := 1048) (at' 24 ▸ ht)) (by decide) (by decide)⟩

/-- **A link's error** from the join (`3383`): its block freed, the failure's exit. -/
theorem linkErr [ObPin] (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evJ 3383) eb (v :: l) m mo g st) (he : LinkErr F.c eb st.data)
    (hno : EvAll F fun sk ↦ replay sk m v = none) {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨cap, ptr, hax, hlt, heb, hptr, htag⟩ := he
  have hcap : cap < 2 ^ 64 := by omega
  -- the tag's test and the exit
  have fin : ∀ {st' : MachineState}, EvM F (evB 4370 4339) [] (v :: l) m mo g st' →
      WordAt st'.data.dmem (F.c.R + BitVec.ofNat 64 284) 4 0 → Eventually (step1 Host.exe) R st' := fun {st'} h' ht ↦ by
    have eT : (Sym.load 0 292 4).eval ((evB 4370 4339).envAt F.c.k g st'.data) = BitVec.ofNat 64 0 :=
      frame_loadK (Env.base_eq (h'.reg0 (rest := []) rfl)) (o := 284) ht
    have no5 : ∀ {b : Bool}, (SBool.not (.cmp .eq .W32 (.load 0 292 4) (.lit 5))).eval
        ((evB 4370 4339).envAt F.c.k g st'.data) = b → b ≠ false := fun hb e ↦ by
      have h5 := (cond_ne32 hb).mpr e
      rw [eT] at h5
      exact absurd (show (0 : Nat) = 5 from h5) (by decide)
    obtain ⟨-, -, -, -, -, -, hw⟩ := wB4370_f0
    exact At2.walkB hp h'.at2 wB4370 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦
      kF _ _ (h'.toFail hL hno (rest := []) rfl hm2 hw hpc2 wB4370_0_4339.1 wB4370_0_4339.2),
      fun _ ⟨_, hc, _⟩ ↦ absurd rfl (no5 hc.2.1), fun _ ⟨_, hc, _⟩ ↦ absurd rfl (no5 hc.2.1), trivial⟩
  obtain ⟨-, -, -, -, -, rmem, hws⟩ := wJ3383_f0
  refine At2.walkB hp h.at2 wJ3383 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_,
    trivial⟩
  · exact absurd (hax.symm.trans ((cond_eq64 hc1.1).mpr rfl)) (capNe hlt)
  have h1 := h.toBlock (i := 4364) (r := 4370) hL (rest := []) rfl hm1 hws hpc1 wJ3383_0_4364.1 wJ3383_0_4364.2
  have hax1 : reg st1.data .rax = BitVec.ofNat 64 cap := (hm1.regs .rax _ wJ3383_k).trans hax
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro h.at2.wf rmem
  rw [← hd1] at hptr htag
  have h0 := h1.reg0 (rest := []) rfl
  have tst : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      ((evB 4364 4370).envAt F.c.k g st1.data) = b → (cap = 0 ↔ b = true) := fun hb ↦
    cond_test0 (E := (evB 4364 4370).envAt F.c.k g st1.data) (x := .reg .rax) hax1 hcap hb
  refine At2.walkB hp h1.at2 wB4364 ⟨trivial, rfl, trivial⟩ ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_,
    fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
  · -- nothing to free
    obtain ⟨-, -, -, -, -, qmem, hw2⟩ := wB4364_f0
    obtain rfl : eb = [] := heb.elim (·.2) fun e ↦ absurd ((tst hc2.1).mpr rfl) e.1
    refine fin (h1.toBlock (i := 4370) (r := 4339) hL (rest := []) rfl hm2 hw2 hpc2 wB4364_0_4370.1 wB4364_0_4370.2) ?_
    rw [hm2.dmem_eq_ro h1.at2.wf qmem]
    exact htag
  · -- the block freed
    obtain ⟨qdi, qsp, -, -, -, -, qmem, hw2⟩ := wB4364_f1
    obtain rfl : eb = [(BitVec.ofNat 64 ptr, cap)] :=
      heb.elim (fun e ↦ absurd ((tst hc2.1).mp e.1) (by decide)) (·.2)
    have hdi : reg st2.data .rdi = BitVec.ofNat 64 ptr :=
      (hm2.regs .rdi _ qdi).trans (frame_load (Env.base_eq h0) (o := 496) hptr)
    refine h1.freeCall hL hK hm2 hw2 qsp hpc2 (B := evB 4370 4339) rfl rfl rfl (bd := evAligned) rfl
      (evAligned_ok hL h1.base) (fun hA ↦ ⟨(sc_at hA rfl).1, sc_saved hA rfl hL⟩) wB4364_1_4370.1 wB4364_1_4370.2
      (fun hat ↦ hat.free hL D hdi) fun st3 h3 _ hfr ↦ fin h3 (WordAt.of_agree htag fun x hx ↦ ?_)
    obtain ⟨_, _, _, hE⟩ := h1.ev
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hfr (284 + x) (by omega)).trans
      (call_frame h1.at2 h0 (hE.env.objs.1.1 (F.c.R - 8#64, 2456) (by simp)) hm2 qmem (by omega))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
