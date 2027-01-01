module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import ProverAsm.Runtime.X64.Topology.Stat.State
public import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A function of `Topology/Stat` between its calls

- `wsI`, `rsI`: the statics that the functions write, and what they read of the image. `io_fn`: the entry `IoOk` gives
  a function's frame, writes and reads (`Spawn/Kit.lean`'s `Fn`).
- `img_match`: a walk's state (`stS`) holds. `Fn.stepE`: a walk that may also read the thread's `errno`.
- `Md`: a state of the body: RSP, the pushed registers and the return address in the frame, the callee-saved registers
  the code leaves alone, further known registers. `Md.start` a prologue, `Md.leaf` a walk, `Md.call` a call, `Md.retn`
  the return, `Md.tail` a tail call.
- `os_word`: `OS_FUNCTIONS` holds std's table after an error.
-/

namespace ProverAsm.Runtime.Topo.Stat

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn limLow frm Wr OffBlks env_wf ptr_frm frm_ret frm_top lim_wr got_slot
  apart_got at0 load_frm offBlks_nil scratch_ret lim_cases)
open ProverAsm.Runtime.Topo.HashSet (svOf pushedOk poppedOk keepsAll retsTo retsTo_ok)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-! ## The image -/

/-- `OS_FUNCTIONS`, `STATX_SAVED_STATE`. -/
abbrev osF [Kraken.Labels] : BitVec 64 := (Kraken.label! hrkOsFunctions).toBitVec
@[inherit_doc osF]
abbrev stSt [Kraken.Labels] : BitVec 64 := addrOf statxStateLabel

/-- std's table. -/
abbrev osT [Kraken.Labels] : BitVec 64 := (Kraken.label! hrkOsTable).toBitVec

/-- The statics that the functions write. -/
abbrev wsI [Kraken.Labels] : List Blk := [(osF, 8), (stSt, 1)]

/-- What they read of the image. -/
def rsI [Kraken.Labels] : List Blk :=
  [(gotAddr "__errno_location", 8), (gotAddr "stat64", 8), (gotAddr "fstat64", 8), (gotAddr "lseek64", 8),
    (gotAddr "statx", 8), (osT, 24), ((Kraken.label! ".LJTI1108_0").toBitVec, 16),
    ((Kraken.label! decodeKindTable).toBitVec, 122), ((Kraken.label! nulMsgLabel).toBitVec, 24),
    ((Kraken.label! emptyPath).toBitVec, 1), (gotAddr "memcpy", 8), (gotAddr "free", 8), (gotAddr "syscall", 8)]

/-- The word of `statx`'s slot. -/
def sxV [Kraken.Labels] (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m.dmem (gotAddr "statx") 8)

/-- A walk's variables: `statx`'s slot, then two of its own. -/
def vr [Kraken.Labels] (m : MachineData) (a b : BitVec 64) : Nat → BitVec 64
  | 0 => sxV m
  | 1 => a
  | _ => b

/-- The thread's `errno`, where a walk reads it. -/
def exL (e : Option (BitVec 64)) : List Blk := e.toList.map (·, 4)

/-- **The thread's `errno`** at `a`, for a walk with the windows `wins`: 4 bytes that were the runtime's when
`__errno_location` gave them, so none that the function writes. -/
def ErrCell (σ0 : RtState) (take : List Blk) (m0 : MachineData) (wins : List Blk) (m : MachineData) (a : BitVec 64) :
    Prop :=
  Mapped m.dmem a 4 ∧ NoWrap a 4 ∧ ∀ i < 4, Zone σ0 take m0 (a + BitVec.ofNat 64 i) ∧
    ¬ InBlks wins (a + BitVec.ofNat 64 i)

/-- What the function writes of its caller's: its result, if it has one, and the statics. -/
abbrev wsF [Kraken.Labels] (out : Option Blk) : List Blk := out.toList ++ wsI

/-! ## A state of the body -/

/-- **A state of the body**, RSP `d` above the frame's base, holding the blocks `L`. -/
structure Md [Kraken.Labels] (rt : Runtime) (S F : Nat) (σ0 : RtState) (take ws R : List Blk) (m0 : MachineData)
    (pu : List (Reg64 × Nat)) (cs : List Reg64) (d : Nat) (σ : RtState) (L : List Blk) (kr : List (Reg64 × BitVec 64))
    (m : MachineData) : Prop where
  body : Body rt σ0 take (Wr S ws m0) R m0 σ L m
  rsp : reg m .rsp = frm F m0 + BitVec.ofNat 64 d
  df : m.df = false
  saved : ∀ q ∈ svOf F m0 pu, WordAt m.dmem (frm F m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat
  cs : ∀ r ∈ cs, reg m r = reg m0 r
  kr : AllOf (fun q ↦ reg m q.1 = q.2) kr

/-- The pushes are above `b` and in the frame. -/
def puOk (b F : Nat) (pu : List (Reg64 × Nat)) : Bool :=
  pu.all (fun q ↦ decide (b ≤ q.2) && decide (q.2 + 8 ≤ F + 8)) && decide (b ≤ F)

/-- The environment of a walk of the function with the result `out`, a window `win` and `errno` at `e`. -/
abbrev EI [Kraken.Labels] (F : Nat) (out win : Option Blk) (e : Option (BitVec 64)) (m0 : MachineData)
    (a b ret : BitVec 64) (m : MachineData) : Env :=
  env F (wsF out) win.toList (rsI ++ exL e) m0 (vr m0 a b) ret m

/-- Where a walk writes: the environment that `Fn.keep` and the like take. -/
abbrev EL [Kraken.Labels] (F : Nat) (out win : Option Blk) (m0 : MachineData) (a b ret : BitVec 64)
    (m : MachineData) : Env :=
  env F (wsF out) win.toList rsI m0 (vr m0 a b) ret m

/-- Every callee-saved register is pushed or left alone. -/
def allSaved (cs : List Reg64) (pu : List (Reg64 × Nat)) : Bool :=
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ cs.any (· == r) || pu.any (·.1 == r)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S F S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64}
  {take ws rs wins L L' R tk gv : List Blk} {m0 m m1 m2 : MachineData} {vars : Nat → BitVec 64} {ret a p : BitVec 64}
  {n o v : Nat} {G : BitVec 64 → Prop} {lim : List (Nat × Nat × Nat)} {out win : Option Blk} {e : Option (BitVec 64)}

/-! ## The entry's facts -/

theorem osF_mem : (osF, 8) ∈ hrkWrites := by simp [hrkWrites]

theorem stSt_mem : (stSt, 1) ∈ stdStatics tb := by simp [stdStatics]

theorem io_pre (h : IoOk rt S σ tb take m) : RtPre rt S σ m := h.1.1.1

theorem io_img (h : IoOk rt S σ tb take m) : TopoImage S σ tb m := h.2.1.2.2.2.2.2.2.2

theorem io_rnd (h : IoOk rt S σ tb take m) : RandomInit S σ m := h.2.1.2.2.2.2.2.1

/-- The statics that the functions write, as out bytes. -/
theorem io_ws (h : IoOk rt S σ tb take m) : OutOk σ S m osF 8 ∧ OutOk σ S m stSt 1 ∧ Apart osF 8 stSt 1 := by
  obtain ⟨-, -, -, -, hst, hrn, hsd, -⟩ := h.2.1
  obtain ⟨h1, h2, h3⟩ := hst _ osF_mem
  obtain ⟨h4, h5, h6⟩ := hsd.1 _ (stSt_mem (tb := tb))
  have h7 : ∀ i < 1, StdStatic tb (stSt + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, stSt_mem, inRange_at h5 hi⟩
  refine ⟨⟨⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).2, (h3 i hi).1⟩⟩, hrn.2.2.2.2.2.2.2.2.1 _ osF_mem⟩,
    ⟨⟨h4, h5, fun i hi ↦ ⟨(hsd.2.2 _ (h7 i hi)).2.1, (hsd.2.2 _ (h7 i hi)).1⟩⟩, h6⟩,
    Or.symm (apart_of_off (by decide) (by decide) h5 h2 fun i hi hp ↦ (hsd.2.2 _ (h7 i hi)).2.2 (.inr
      ⟨_, List.mem_append_left _ osF_mem, hp⟩))⟩

/-- A region of the image that the functions read. -/
theorem io_img_rs (h : IoOk rt S σ tb take m) {r : Blk} (hr : r ∈ topoImageReads) (h0 : 0 < r.2) :
    CallerBytes σ S m r.1 r.2 ∧ 0 < r.2 ∧ (∀ w ∈ wsI, Apart w.1 w.2 r.1 r.2) ∧ ∀ p, InRange r.1 r.2 p → Named tb p := by
  obtain ⟨h1, h2, h3⟩ := (io_img h).1 r hr
  obtain ⟨⟨h4, -⟩, ⟨h5, -⟩, -⟩ := io_ws h
  have hi : ∀ i < r.2, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ inRange_at h2 hi
  refine ⟨⟨h1, h2, fun i hi' ↦ ⟨(h3 _ (hi i hi')).2.1, (h3 _ (hi i hi')).1⟩⟩, h0, fun w hw ↦ ?_,
    fun p hp ↦ .inl ⟨r, hr, hp⟩⟩
  simp only [wsI, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.symm (apart_of_off h0 (Nat.zero_lt_succ _) h2 h4.2.1 fun i hi' hp ↦ (h3 _ (hi i hi')).2.2.2 ⟨_, mem_hrk osF_mem,
      hp⟩)
  · exact Or.symm (apart_of_off h0 (Nat.zero_lt_succ _) h2 h5.2.1 fun i hi' hp ↦
      (h3 _ (hi i hi')).2.2.2 ⟨_, mem_std stSt_mem, hp⟩)

/-- A region that `hashmap_random_keys` reads too. -/
theorem io_hrk_rs (h : IoOk rt S σ tb take m) {r : Blk} (hr : r ∈ hrkReads) (h0 : 0 < r.2)
    (hm : Mapped m.dmem r.1 r.2) :
    CallerBytes σ S m r.1 r.2 ∧ 0 < r.2 ∧ (∀ w ∈ wsI, Apart w.1 w.2 r.1 r.2) ∧ ∀ p, InRange r.1 r.2 p → Named tb p := by
  have hrn := io_rnd h
  have hr' : r ∈ hrkRegions := List.mem_append_right _ hr
  obtain ⟨h1, h2⟩ := hrn.2.2.2.2.2.2.1 r hr'
  have hsd := h.2.1.2.2.2.2.2.2.1
  obtain ⟨-, ⟨h5, -⟩, -⟩ := io_ws h
  refine ⟨⟨hm, h1, fun i hi ↦ ⟨(h2 i hi).2, (h2 i hi).1⟩⟩, h0, fun w hw ↦ ?_, fun p hp ↦ .inr (.inl ⟨r, hr', hp⟩)⟩
  simp only [wsI, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hrn.2.2.2.2.2.1 _ osF_mem r hr
  · exact Or.symm (apart_of_off h0 (Nat.zero_lt_succ _) h1 h5.2.1 fun i hi hp ↦
      (hsd.2.2 _ ⟨_, stSt_mem, hp⟩).2.2 (.inr ⟨r, hr', inRange_at h1 hi⟩))

/-- **What the functions read**: the caller's bytes, apart from the statics, each a byte with a name or in a GOT slot
of the runtime's. -/
theorem io_rs (h : IoOk rt S σ tb [] m) : ∀ r ∈ rsI, CallerBytes σ S m r.1 r.2 ∧ 0 < r.2 ∧
    (∀ w ∈ wsI, Apart w.1 w.2 r.1 r.2) ∧
    ((∀ p, InRange r.1 r.2 p → Named tb p) ∨ ∃ l ∈ runtimeSyms, r = (gotAddr l, 8)) := by
  have hrn := io_rnd h
  obtain ⟨h1, h2, h3⟩ := io_ws h
  have sl : ∀ l ∈ topoLibcSyms ++ ["statx"], ((gotAddr l, 8) : Blk) ∈ topoImageReads := fun l hl ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
  have ca : ∀ q ∈ topoImageCallees, (((Kraken.label! q.1).toBitVec, q.2) : Blk) ∈ topoImageReads := fun q hq ↦
    List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩)
  have weak : ∀ {r : Blk}, (CallerBytes σ S m r.1 r.2 ∧ 0 < r.2 ∧ (∀ w ∈ wsI, Apart w.1 w.2 r.1 r.2) ∧
      ∀ p, InRange r.1 r.2 p → Named tb p) → CallerBytes σ S m r.1 r.2 ∧ 0 < r.2 ∧
      (∀ w ∈ wsI, Apart w.1 w.2 r.1 r.2) ∧ ((∀ p, InRange r.1 r.2 p → Named tb p) ∨
        ∃ l ∈ runtimeSyms, r = (gotAddr l, 8)) := fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, .inl d⟩
  have gt : ∀ l ∈ runtimeSyms, CallerBytes σ S m (gotAddr l) 8 ∧ 0 < 8 ∧
      (∀ w ∈ wsI, Apart w.1 w.2 (gotAddr l) 8) ∧ ((∀ p, InRange (gotAddr l) 8 p → Named tb p) ∨
        ∃ l' ∈ runtimeSyms, ((gotAddr l, 8) : Blk) = (gotAddr l', 8)) := fun l hl ↦ by
    have hg := (got_slot h.1 hl).2.1
    refine ⟨hg, by decide, fun w hw ↦ ?_, .inr ⟨l, hl, rfl⟩⟩
    simp only [wsI, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact apart_got h1 (Nat.zero_lt_succ _) hg hl
    · exact apart_got h2 (Nat.zero_lt_succ _) hg hl
  intro r hr
  simp only [rsI, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact weak (io_hrk_rs h (by simp [hrkReads, hrkLibcSyms]) (Nat.zero_lt_succ _)
      (hrn.2.2.2.1.1 "__errno_location" (by simp [hrkLibcSyms])).1)
  · exact weak (io_img_rs h (sl "stat64" (by simp [topoLibcSyms])) (Nat.zero_lt_succ _))
  · exact weak (io_img_rs h (sl "fstat64" (by simp [topoLibcSyms])) (Nat.zero_lt_succ _))
  · exact weak (io_img_rs h (sl "lseek64" (by simp [topoLibcSyms])) (Nat.zero_lt_succ _))
  · exact weak (io_img_rs h (sl "statx" (by simp)) (Nat.zero_lt_succ _))
  · exact weak (io_hrk_rs h (by simp [hrkReads]) (Nat.zero_lt_succ _) hrn.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact weak (io_img_rs h (ca (".LJTI1108_0", 16) (by simp [topoImageCallees])) (Nat.zero_lt_succ _))
  · exact weak (io_img_rs h (ca (decodeKindTable, 122) (by simp [topoImageCallees, decodeKindTable]))
      (Nat.zero_lt_succ _))
  · exact weak (io_img_rs h (ca (nulMsgLabel, 24) (by simp [topoImageCallees, nulMsgLabel])) (Nat.zero_lt_succ _))
  · exact weak (io_img_rs h (ca (emptyPath, 1) (by simp [topoImageCallees, emptyPath])) (Nat.zero_lt_succ _))
  · exact gt "memcpy" (by simp [runtimeSyms])
  · exact gt "free" (by simp [runtimeSyms])
  · exact gt "syscall" (by simp [runtimeSyms])

/-- **The function**: its frame, its result `out` and the statics to write, the image to read. -/
theorem io_fn (h : IoOk rt S σ0 tb [] m0) (ho : ∀ o ∈ out, OutN σ0 S tb m0 o.1 o.2 ∧ 0 < o.2) (hF : F ≤ S) :
    Fn rt S F σ0 [] (wsF out) rsI m0 := by
  obtain ⟨h1, h2, h3⟩ := io_ws h
  have hrs := io_rs h
  -- The result is apart from every range with a name.
  have key : ∀ o ∈ out, ∀ r : Blk, CallerBytes σ0 S m0 r.1 r.2 → 0 < r.2 → (∀ p, InRange r.1 r.2 p → Named tb p) →
      Apart o.1 o.2 r.1 r.2 := fun o hm r hc h0 hn ↦
    apart_of_off (ho o hm).2 h0 (ho o hm).1.1.1.2.1 hc.2.1 fun i hi hp ↦ (ho o hm).1.2 i hi (hn _ hp)
  have hwn : ∀ w ∈ wsI, OutOk σ0 S m0 w.1 w.2 ∧ 0 < w.2 ∧ ∀ p, InRange w.1 w.2 p → Named tb p := fun w hw ↦ by
    simp only [wsI, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨h1, Nat.zero_lt_succ _, fun p hp ↦ .inr (.inl ⟨_, List.mem_append_left _ osF_mem, hp⟩)⟩
    · exact ⟨h2, Nat.zero_lt_succ _, fun p hp ↦ .inr (.inr (.inl ⟨_, stSt_mem, hp⟩))⟩
  have hoL : ∀ w ∈ out.toList, w ∈ out := fun w hw ↦ Option.mem_toList.mp hw
  refine ⟨h.1, hF, fun w hw ↦ ?_, ?_, fun r hr ↦ ⟨(hrs r hr).1, (hrs r hr).2.1, offBlks_nil⟩, fun w hw r hr ↦ ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact ⟨(ho w (hoL w hw)).1.1, (ho w (hoL w hw)).2, offBlks_nil⟩
    · exact ⟨(hwn w hw).1, (hwn w hw).2.1, offBlks_nil⟩
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_pair.mpr h3, fun w hw w' hw' ↦
      key w (hoL w hw) w' (hwn w' hw').1.1 (hwn w' hw').2.1 (hwn w' hw').2.2⟩
    cases out <;> simp
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨hc, h0, -, hn | ⟨l, hl, rfl⟩⟩ := hrs r hr
      · exact key w (hoL w hw) r hc h0 hn
      · exact apart_got (ho w (hoL w hw)).1.1 (ho w (hoL w hw)).2 hc hl
    · exact (hrs r hr).2.2.1 w hw

/-- **`statx`'s slot** holds the function's address, or `0`. -/
theorem sxV_or (h : IoOk rt S σ tb take m) : sxV m = (Kraken.label! "statx").toBitVec ∨ sxV m = 0#64 := by
  unfold sxV
  refine (io_img h).2.2.1.imp (fun h ↦ ?_) fun h ↦ ?_
  · rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [h.2]

/-- std's table: `decode_error_kind`. -/
theorem img_dec (h : IoOk rt S σ tb take m) :
    WordAt m.dmem (osT + 8#64) 8 (Kraken.label! decodeKindLabel).toBitVec.toNat :=
  (io_img h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `exists`' jump table. -/
theorem img_jmp (h : IoOk rt S σ tb take m) : JumpTab m.dmem ".LJTI1108_0" 4
    (fun i ↦ [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"].getD i "") :=
  (io_img h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- What the image's regions hold, at any state of the body. -/
theorem ro_words (h : IoOk rt S σ0 tb [] m0) (hf : Fn rt S F σ0 [] ws rsI m0)
    (hB : Body rt σ0 [] (Wr S ws m0) R m0 σ L m) :
    WordAt m.dmem (gotAddr "__errno_location" + BitVec.ofNat 64 0) 8 (Kraken.label! "__errno_location").toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "stat64" + BitVec.ofNat 64 0) 8 (Kraken.label! "stat64").toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "fstat64" + BitVec.ofNat 64 0) 8 (Kraken.label! "fstat64").toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "lseek64" + BitVec.ofNat 64 0) 8 (Kraken.label! "lseek64").toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "statx" + BitVec.ofNat 64 0) 8 (sxV m0).toNat ∧
    WordAt m.dmem (osT + BitVec.ofNat 64 8) 8 (Kraken.label! decodeKindLabel).toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 (Kraken.label! "memcpy").toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.label! "free").toBitVec.toNat ∧
    WordAt m.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 (Kraken.label! "syscall").toBitVec.toNat := by
  have hi := io_img h
  have ww : ∀ {r : Blk}, r ∈ rsI → ∀ {o v : Nat}, o + 8 ≤ r.2 → WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) 8 v →
      WordAt m.dmem (r.1 + BitVec.ofNat 64 o) 8 v := fun hr _ _ ho hv ↦ hf.rs_word hB hr ho hv
  have gt : ∀ l ∈ runtimeSyms, WordAt m0.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat :=
    fun l hl ↦ at0 (got_slot h.1 hl).1
  have hs : WordAt m0.dmem (gotAddr "statx") 8 (sxV m0).toNat := by
    have h1 : Mapped m0.dmem (gotAddr "statx") 8 := hi.2.2.1.elim (·.1) (·.1)
    have h2 := wordOf_lt_pow m0.dmem (gotAddr "statx") 8
    rw [sxV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h2 (by decide))]
    exact wordAt_self h1
  exact ⟨ww (r := (gotAddr "__errno_location", 8)) (by simp [rsI]) (by simp)
      (at0 ((io_rnd h).2.2.2.1.1 _ (by simp [hrkLibcSyms]))),
    ww (r := (gotAddr "stat64", 8)) (by simp [rsI]) (by simp) (at0 (hi.2.1 _ (by simp [topoLibcSyms]))),
    ww (r := (gotAddr "fstat64", 8)) (by simp [rsI]) (by simp) (at0 (hi.2.1 _ (by simp [topoLibcSyms]))),
    ww (r := (gotAddr "lseek64", 8)) (by simp [rsI]) (by simp) (at0 (hi.2.1 _ (by simp [topoLibcSyms]))),
    ww (r := (gotAddr "statx", 8)) (by simp [rsI]) (by simp) (at0 hs),
    ww (r := (osT, 24)) (by simp [rsI]) (by simp) (img_dec h),
    ww (r := (gotAddr "memcpy", 8)) (by simp [rsI]) (by simp) (gt _ (by simp [runtimeSyms])),
    ww (r := (gotAddr "free", 8)) (by simp [rsI]) (by simp) (gt _ (by simp [runtimeSyms])),
    ww (r := (gotAddr "syscall", 8)) (by simp [rsI]) (by simp) (gt _ (by simp [runtimeSyms]))⟩

/-! ## A walk's state -/

omit [Kraken.Labels] in
theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' → AllOf P (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

/-- **A walk's state holds** at a state of the body. -/
theorem img_match (h : IoOk rt S σ0 tb [] m0) (hf : Fn rt S F σ0 [] (wsF out) rsI m0)
    (hB : Body rt σ0 [] (Wr S (wsF out) m0) R m0 σ L m) (hv : vars 0 = sxV m0) {regs : List (Reg64 × Sym)}
    {bounds : List (Sym × Nat)} {kn : List Write}
    (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m)) regs)
    (hb : AllOf (fun q ↦ (q.1.eval (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m)).toNat < q.2) bounds)
    (hk : AllOf (fun w ↦ ∃ (b : BitVec 64) (x : BitVec 64),
      (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m).base w.r = b ∧
      w.v.eval (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m) = x ∧
        WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat) kn) :
    Match (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m)
      (stS F (out.toList.map (·.2)) (win.toList.map (·.2)) regs bounds kn e.isSome) m := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := ro_words h hf hB
  have hro : ∀ {w : Write} {b x : BitVec 64}, (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m).base w.r = b →
      w.v.eval (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m) = x →
      WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat → ∃ (b : BitVec 64) (x : BitVec 64),
        (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m).base w.r = b ∧
        w.v.eval (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m) = x ∧
          WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat := fun a b c ↦ ⟨_, _, a, b, c⟩
  have hkn : AllOf (fun w ↦ ∃ (b : BitVec 64) (x : BitVec 64),
      (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m).base w.r = b ∧
      w.v.eval (env F (wsF out) win.toList (rsI ++ exL e) m0 vars ret m) = x ∧
        WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat)
      (roKn ((out.toList.map (·.2)).length + (win.toList.map (·.2)).length + 3)) := by
    rcases out with _ | o <;> rcases win with _ | w <;>
      exact ⟨hro rfl rfl g1, hro rfl rfl g2, hro rfl rfl g3, hro rfl rfl g4, hro rfl hv g5, hro rfl rfl g6,
        hro rfl rfl g7, hro rfl rfl g8, hro rfl rfl g9, trivial⟩
  have hall := allOf_append hk hkn
  rcases out with _ | o <;> rcases win with _ | w <;> rcases e with _ | e <;>
    exact Spawn.cut_match rfl
      (by repeat' first | exact trivial | refine And.intro rfl ?_) hr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ hb trivial hall

/-! ## `errno` -/

omit [Kraken.Labels] in
theorem mem_exL {r : Blk} (h : r ∈ exL e) : ∃ a ∈ e, r = (a, 4) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨a, Option.mem_toList.mp ha, rfl⟩

theorem ErrCell.of_owned (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins) {a : BitVec 64}
    (h : ErrnoOwned σ m.dmem a) : ErrCell σ0 take m0 wins m a :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨hB.own _ (h.2.2 i hi), fun hp ↦ (hB.blk_byte (Spawn.wins_in hw hp)).2 (h.2.2 i hi)⟩⟩

omit [Kraken.Labels] in
theorem ErrCell.kept {a : BitVec 64} (h : ErrCell σ0 take m0 wins m a) (hk : Kept m.dmem m1.dmem) :
    ErrCell σ0 take m0 wins m1 a := ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

/-- **The environment of a walk that may read `errno`** is well formed: the walks write no byte of it. -/
theorem env_wfE (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins)
    (he : ∀ a ∈ e, ErrCell σ0 take m0 wins m a) : (env F ws wins (rs ++ exL e) m0 vars ret m).WFRo := by
  have h0 : (env F ws wins rs m0 vars ret m).WFRo := env_wf h hB hw
  have hreg : ∀ {r : Nat} {b : BitVec 64} {k : Nat}, (env F ws wins (rs ++ exL e) m0 vars ret m).regions[r]? =
      some (b, k) → (env F ws wins rs m0 vars ret m).regions[r]? = some (b, k) ∨ ∃ a ∈ e, (b, k) = (a, 4) := by
    intro r b k hb
    have hb : ((((frm F m0, F + 8) :: (ws ++ wins)) ++ (rs ++ exL e)))[r]? = some (b, k) := hb
    rw [← List.append_assoc] at hb
    by_cases hr : r < (((frm F m0, F + 8) :: (ws ++ wins)) ++ rs).length
    · rw [List.getElem?_append_left hr] at hb
      exact .inl hb
    · rw [List.getElem?_append_right (Nat.not_lt.mp hr)] at hb
      exact .inr (mem_exL (List.mem_of_getElem? hb))
  -- No byte that a walk may write can be one of it.
  have hfree : ∀ {r : Nat} {b : BitVec 64} {k : Nat}, r ∉ (env F ws wins (rs ++ exL e) m0 vars ret m).roRegions →
      (env F ws wins (rs ++ exL e) m0 vars ret m).regions[r]? = some (b, k) → 0 < k ∧ NoWrap b k ∧
        ∀ p, InRange b k p → ¬ (Zone σ0 take m0 p ∧ ¬ InBlks wins p) := by
    intro r b k hr hb
    have hb : (((frm F m0, F + 8) :: (ws ++ wins)) ++ (rs ++ exL e))[r]? = some (b, k) := hb
    have hlt : r < ((frm F m0, F + 8) :: (ws ++ wins)).length := by
      refine Classical.byContradiction fun hc ↦ hr ?_
      have := (List.getElem?_eq_some_iff.mp hb).1
      rw [List.length_append] at this
      show r ∈ List.range' _ _
      rw [List.mem_range'_1]
      rw [List.length_cons] at hc this
      omega
    rw [List.getElem?_append_left hlt] at hb
    rcases List.mem_cons.mp (List.mem_of_getElem? hb) with hq | hq
    · cases hq
      refine ⟨Nat.succ_pos _, h.frm_noWrap, fun p hp ho ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact h.scr_zone (h.frm_scr hi) ho.1
    · rcases List.mem_append.mp hq with hq | hq
      · exact ⟨(h.ws _ hq).2.1, (h.ws _ hq).1.1.2.1, fun p hp ho ↦ (h.ws_byte ⟨_, hq, hp⟩).2.1 ho.1⟩
      · exact ⟨(hw.1 _ hq).2.1, (hw.1 _ hq).1, fun p hp ho ↦ ho.2 ⟨_, hq, hp⟩⟩
  refine ⟨fun r b k hb ↦ ?_, fun r b k hb ↦ ?_, fun r r' b b' k k' hr hne hb hb' ↦ ?_⟩
  · rcases hreg hb with hb | ⟨a, ha, hq⟩
    · exact h0.noWrap r b k hb
    · cases hq
      exact (he _ ha).2.1
  · rcases hreg hb with hb | ⟨a, ha, hq⟩
    · exact h0.mapped r b k hb
    · cases hq
      exact (he _ ha).1
  · obtain ⟨hk0, hnw, hno⟩ := hfree hr hb
    rcases hreg hb' with hb1 | ⟨a, ha, hq⟩
    · rcases hreg hb with hb2 | ⟨a, ha, hq⟩
      · refine h0.disjointOf r r' b b' k k' (fun hc ↦ hr ?_) hne hb2 hb1
        have hc : r ∈ List.range' ((ws ++ wins).length + 1) rs.length := hc
        show r ∈ List.range' ((ws ++ wins).length + 1) (rs ++ exL e).length
        rw [List.mem_range'_1] at hc ⊢
        have : (rs ++ exL e).length = rs.length + (exL e).length := List.length_append
        omega
      · cases hq
        exact absurd ((he _ ha).2.2 0 (by decide)) (hno _ (inRange_at (he _ ha).2.1 (by decide)))
    · cases hq
      exact Or.symm (apart_of_off (by decide) hk0 (he _ ha).2.1 hnw fun i hi hp ↦ hno _ hp ((he _ ha).2.2 i hi))

omit [Kraken.Labels] in
/-- Where the writes are does not depend on what is read. -/
theorem inLim_of {rs' : List Blk} (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim)
    (hp : InLim (env F ws wins rs' m0 vars ret m) lim p) : InLim (env F ws wins rs m0 vars ret m) lim p := by
  obtain ⟨q, hq, b, sz, hb, h3⟩ := hp
  obtain ⟨w, hw, -⟩ := mem_of_allOf hl hq
  have hlt : q.1 < ((frm F m0, F + 8) :: (ws ++ wins)).length := by
    have := (List.getElem?_eq_some_iff.mp hw).1
    simpa using this
  refine ⟨q, hq, b, sz, ?_, h3⟩
  have hb : (((frm F m0, F + 8) :: (ws ++ wins)) ++ rs')[q.1]? = some (b, sz) := hb
  show (((frm F m0, F + 8) :: (ws ++ wins)) ++ rs)[q.1]? = some (b, sz)
  rw [List.getElem?_append_left hlt] at hb ⊢
  exact hb

/-- What one leaf writes, more exactly than its walk. -/
theorem lim_off {rs' : List Blk} {Sy : SState} (hm : Match (env F ws wins rs' m0 vars ret m) Sy m1)
    (hwf : (env F ws wins rs' m0 vars ret m).WFRo) (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim)
    (hw : writesWithin Sy lim = true) :
    SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim) := fun p hp ↦
  hm.sameOutside_within hwf hw p fun h' ↦ hp (inLim_of hl h')

/-! ## A state of the body -/

omit [Kraken.Labels] in
theorem sv_off {b : Nat} {pu : List (Reg64 × Nat)} (h : puOk b F pu = true) {q : Nat × BitVec 64}
    (hq : q ∈ svOf F m0 pu) : b ≤ q.1 ∧ q.1 + 8 ≤ F + 8 := by
  simp only [puOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
  rcases hq with ⟨x, hx, rfl⟩ | rfl
  · exact h.1 x hx
  · exact ⟨h.2, Nat.le_refl _⟩

variable {pu : List (Reg64 × Nat)} {cs : List Reg64} {d d' b : Nat} {kr kr' : List (Reg64 × BitVec 64)} {Sy : SState}
  {rs' : List Blk}

/-- **A prologue.** -/
theorem Md.start (h : Fn rt S F σ0 take ws rs m0) (hB0 : Body rt σ0 take (Wr S ws m0) R m0 σ0 L m0)
    (hw : Wins L wins) (hdf : m0.df = false) (hm : Match (env F ws wins rs' m0 vars ret m0) Sy m1)
    (hB : Body rt σ0 take (Wr S ws m0) R m0 σ0 L m1)
    (hs : SameOutside m0.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m0) lim))
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim) (ho : limLow F lim = true)
    (hd : Sy.reg .rsp = some (.ptr 0 (d : Int))) (hp : pushedOk F pu Sy = true) (hc : keepsAll cs Sy = true)
    (hkr : AllOf (fun q ↦ reg m1 q.1 = q.2) kr) : Md rt S F σ0 take ws R m0 pu cs d σ0 L kr m1 := by
  refine ⟨hB, (hm.regs _ _ hd).trans (ptr_frm d), hm.df.trans hdf, fun q hq ↦ ?_, fun r hr ↦ ?_, hkr⟩
  · rw [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨x, hx, rfl⟩ | rfl
    · have h2 := List.all_eq_true.mp hp x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h2
      exact word_written hm (r := 0) (b := frm F m0) (sz := F + 8) rfl h2.1 (v := .reg x.1) h2.2
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    · exact h.keep hB0 hw hl hs ho (Nat.le_refl _) h.ret_word
  · exact hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hc r hr))

/-- The entry, before the prologue. -/
theorem Md.at_entry (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ0 L m0)
    (hdf : m0.df = false) : Md rt S F σ0 take ws R m0 [] cs F σ0 L [] m0 :=
  ⟨hB, (frm_top F m0).symm, hdf, fun q hq ↦ by
    rw [svOf, List.map_nil, List.nil_append, List.mem_singleton] at hq
    subst hq
    exact h.ret_word, fun _ _ ↦ rfl, trivial⟩

/-- **A walk keeps the frame.** -/
theorem Md.leaf (h : Fn rt S F σ0 take ws rs m0) (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m) (hw : Wins L wins)
    (hm : Match (env F ws wins rs' m0 vars ret m) Sy m1) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim))
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim) (ho : limLow b lim = true) (hb : puOk b F pu = true)
    (hd : Sy.reg .rsp = some (.ptr 0 (d' : Int))) (hc : keepsAll cs Sy = true)
    (hkr : AllOf (fun q ↦ reg m1 q.1 = q.2) kr') : Md rt S F σ0 take ws R m0 pu cs d' σ L kr' m1 := by
  refine ⟨hB, (hm.regs _ _ hd).trans (ptr_frm d'), hm.df.trans hM.df, fun q hq ↦ ?_, fun r hr ↦ ?_, hkr⟩
  · obtain ⟨h1, h2⟩ := sv_off hb hq
    refine h.keep hM.body hw hl hs (List.all_eq_true.mpr fun x hx ↦ ?_) (by omega) (hM.saved q hq)
    have := List.all_eq_true.mp ho x hx
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.ble_eq] at this ⊢
    omega
  · exact (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hc r hr))).trans (hM.cs r hr)

omit [Kraken.Labels] in
theorem allOf_saved {Q : Reg64 → Bool} (hq : (kr.all fun q ↦ Q q.1) = true) (hs : ∀ r, Q r = true → reg m2 r = reg m1 r)
    (h : AllOf (fun q ↦ reg m1 q.1 = q.2) kr) : AllOf (fun q ↦ reg m2 q.1 = q.2) kr := by
  induction kr with
  | nil => trivial
  | cons q l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hq
    exact ⟨(hs _ hq.1).trans h.1, ih hq.2 h.2⟩

/-- **A call**, RSP at the frame's base. -/
theorem Md.call (h : Fn rt S F σ0 take ws rs m0) (hM : Md rt S F σ0 take ws R m0 pu cs 0 σ L kr m1)
    (ef : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hS : F + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → Wr S ws m0 p ∨ InBlks L p)
    (hGf : ∀ o, b ≤ o → o < F + 8 → ¬ G (frm F m0 + BitVec.ofNat 64 o)) (hb : puOk b F pu = true)
    (hc : (cs.all fun r ↦ calleeSaved r) = true) (hk : (kr.all fun q ↦ calleeSaved q.1) = true) :
    Md rt S F σ0 take ws R m0 pu cs 8 σ' (gv ++ L') kr m2 := by
  have hr1 : rspOf m1 = frm F m0 := hM.rsp.trans (BitVec.add_zero _)
  refine ⟨h.back hM.body ef hr1 hS hL hG, by rw [show reg m2 .rsp = _ from hr, hr1], ef.df, fun q hq ↦ ?_,
    fun r hr ↦ (ef.post.1.1 r (List.all_eq_true.mp hc r hr)).trans (hM.cs r hr), allOf_saved hk ef.post.1.1 hM.kr⟩
  obtain ⟨h1, h2⟩ := sv_off hb hq
  exact h.call_frm hM.body ef hr1 hS hL (by omega) (fun i hi ↦ hGf _ (by omega) (by omega)) (hM.saved q hq)

omit [Kraken.Labels] in
theorem saved_cases (h : allSaved cs pu = true) {r : Reg64} (hr : calleeSaved r = true) :
    r ∈ cs ∨ r ∈ pu.map (·.1) := by
  have h1 := List.all_eq_true.mp h r (calleeSaved_mem hr)
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h1
  exact h1.imp (fun ⟨x, hx, he⟩ ↦ Reg64.eq_of_beq he ▸ hx)
    fun ⟨x, hx, he⟩ ↦ Reg64.eq_of_beq he ▸ List.mem_map_of_mem hx

/-- An epilogue's registers. -/
theorem Md.regs (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m) (hm : Match (env F ws wins rs' m0 vars ret m) Sy m1)
    (hpo : poppedOk pu Sy = true) (hc : keepsAll cs Sy = true) (ha : allSaved cs pu = true) :
    ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r := fun r hr ↦ by
  rcases saved_cases ha hr with h2 | h2
  · exact (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hc r h2))).trans (hM.cs r h2)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
    refine (hm.regs x.1 _ (of_decide_eq_true (List.all_eq_true.mp hpo x hx))).trans
      (load_frm rfl (hM.saved (x.2, _) ?_))
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The return address's word. -/
theorem Md.ra (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m) :
    WordAt m.dmem (frm F m0 + BitVec.ofNat 64 F) 8 (retOf m0).toBitVec.toNat :=
  hM.saved (F, _) (List.mem_append_right _ (List.mem_singleton_self _))

/-- **The function's return**, giving its blocks. -/
theorem Md.retn (h : Fn rt S F σ0 take ws rs m0) (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m)
    {st : MachineState} (hm : Match (env F ws wins rs' m0 vars ret m) Sy st.data)
    (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L st.data) (hR : σ0.live.Perm (take ++ R)) (hL : L.Perm gv)
    (hW : ∀ p, InBlks ws p → G p)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 F 8).eval (env F ws wins rs' m0 vars ret m)))
    (hd : Sy.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int))) (hpo : poppedOk pu Sy = true)
    (hc : keepsAll cs Sy = true) (ha : allSaved cs pu = true) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Eff rt S σ0 σ G take gv m0 st.data :=
  ⟨Spawn.ret_pc rfl hM.ra hpc, ((hm.regs _ _ hd).trans (ptr_frm (F + 8))).trans (frm_ret F m0),
    h.eff hB hR hL hW (hM.regs hm hpo hc ha) (hm.df.trans hM.df)⟩

/-- **A tail call**: the callee finds its caller's caller. -/
theorem Md.tail (h : Fn rt S F σ0 take ws rs m0) (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m) (hw : Wins L wins)
    (hm : Match (env F ws wins rs' m0 vars ret m) Sy m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim))
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim) (ho : limLow F lim = true)
    (hd : Sy.reg .rsp = some (.ptr 0 (F : Int))) (hpo : poppedOk pu Sy = true) (hc : keepsAll cs Sy = true)
    (ha : allSaved cs pu = true) : rspOf m1 = rspOf m0 ∧ retOf m1 = retOf m0 ∧ m1.df = false ∧
      ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r := by
  have h1 : rspOf m1 = rspOf m0 := ((hm.regs _ _ hd).trans (ptr_frm F)).trans (frm_top F m0)
  refine ⟨h1, ?_, hm.df.trans hM.df, hM.regs hm hpo hc ha⟩
  have h2 := h.keep hM.body hw hl hs ho (Nat.le_refl _) hM.ra
  rw [frm_top] at h2
  rw [retOf_eq_word m1, h1, word_of_wordAt h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact Int64.ofBitVec_toBitVec _

/-- **After a tail call's callee**: the function's effect. -/
theorem Md.tail_eff (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (h1 : rspOf m1 = rspOf m0) (h3 : ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r)
    (hR : σ0.live.Perm (take ++ R)) (hS : S' ≤ S) (ef : Eff rt S' σ σ' G tk gv m1 m2) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → Wr S ws m0 p ∨ InBlks L p) {G' : BitVec 64 → Prop} (hW : ∀ p, InBlks ws p → G' p)
    {gv' : List Blk} (hgv : (gv ++ L').Perm gv') : Eff rt S σ0 σ' G' take gv' m0 m2 := by
  have hB2 := hB.call ef hL fun p hp ↦ hp.elim (hG p) fun hp ↦ .inl (.inl (by
    have h4 := h.pre.1.1
    rw [scratch_iff (by rw [h1]; omega), h1] at hp
    rw [scratch_iff h4]
    omega))
  exact h.eff hB2 hR hgv hW (fun r hr ↦ (ef.post.1.1 r hr).trans (h3 r hr)) ef.df

/-- **A stretch that reads only** and changes the registers `cl`. -/
theorem Md.kp (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m) {cl : List Reg64} (hk : PerfCores.Kp cl m m1)
    (h1 : cl.contains .rsp = false) (h2 : (cs.all fun r ↦ !cl.contains r) = true)
    (h3 : AllOf (fun q ↦ reg m1 q.1 = q.2) kr') : Md rt S F σ0 take ws R m0 pu cs d σ L kr' m1 :=
  ⟨hM.body.congr hk.mem, (hk.regs .rsp h1).trans hM.rsp, hk.df.trans hM.df, by rw [hk.mem]; exact hM.saved,
    fun r hr ↦ (hk.regs r (by simpa using List.all_eq_true.mp h2 r hr)).trans (hM.cs r hr), h3⟩

/-- Blocks that the function does not count any more, or in another order. -/
theorem Md.perm (hM : Md rt S F σ0 take ws R m0 pu cs d σ L kr m) (hL : L.Perm L') :
    Md rt S F σ0 take ws R m0 pu cs d σ L' kr m :=
  ⟨hM.body.leak (tk := []) hL, hM.rsp, hM.df, hM.saved, hM.cs, hM.kr⟩

/-- **A callee's entry**, RSP at the frame's base. -/
theorem Md.callOk (h : Fn rt S F σ0 take ws rs m0) (hM : Md rt S F σ0 take ws R m0 pu cs 0 σ L kr m) (hS : F + S' ≤ S)
    (h16 : F % 16 = 0) (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk m :=
  h.callOk hM.body (hM.rsp.trans (BitVec.add_zero _)) hS h16 hM.df hL

/-- What a walk writes in the frame only leaves a byte off the stack. -/
theorem frm_same {hi : Nat} (h : Fn rt S F σ0 take ws rs m0) (hh : hi ≤ F)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) [(0, 0, hi)]))
    (hp : ¬ scratchRet m0 S p) : m1.dmem.get? p = m.dmem.get? p := hs p fun h' ↦ hp (h.lim_frm hh h').2.2

omit [Kraken.Labels] in
theorem inBlks_cons {b : Blk} {bs : List Blk} (h : InBlks (b :: bs) p) : InRange b.1 b.2 p ∨ InBlks bs p := by
  obtain ⟨c, hc, hp⟩ := h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inl hp
  · exact .inr ⟨c, hc, hp⟩

theorem ws_io (h : InBlks (wsF none) p) : IoG p :=
  (inBlks_cons h).imp id fun h ↦ (inBlks_cons h).elim id fun h ↦ absurd h not_inBlks_nil

/-- **What the function writes of its caller's.** -/
theorem ws_out (h : InBlks (wsF (some (a, n))) p) : InRange a n p ∨ IoG p := (inBlks_cons h).imp id ws_io

theorem io_ws_in (h : IoG p) : InBlks (wsF out) p := by
  rcases h with h | h
  · exact ⟨(osF, 8), List.mem_append_right _ List.mem_cons_self, h⟩
  · exact ⟨(stSt, 1), List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩

/-- A word of the result that a walk writes. -/
theorem out_word {E : Env} (hm : Match E Sy m) {r sz : Nat} (hb : E.regions[r]? = some (a, sz)) (ho : o + 8 ≤ sz)
    (v : Sym) (hw : ∀ i < 8, findWrite r (o + i) Sy.mem = some (v, i)) :
    WordAt m.dmem (a + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
  word_written hm hb ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

theorem out_word0 {E : Env} (hm : Match E Sy m) {r sz : Nat} (hb : E.regions[r]? = some (a, sz)) (ho : 0 + 8 ≤ sz)
    (v : Sym) (hw : ∀ i < 8, findWrite r (0 + i) Sy.mem = some (v, i)) : WordAt m.dmem a 8 (v.eval E).toNat := by
  have := out_word hm hb ho v hw
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- The same, by the value written. -/
theorem out_val {E : Env} {x : BitVec 64} (hm : Match E Sy m) {r sz : Nat} (hb : E.regions[r]? = some (a, sz))
    (ho : o + 8 ≤ sz) (v : Sym) (hw : ∀ i < 8, findWrite r (o + i) Sy.mem = some (v, i)) (hx : v.eval E = x) :
    WordAt m.dmem (a + BitVec.ofNat 64 o) 8 x.toNat := hx ▸ out_word hm hb ho v hw

theorem out_val0 {E : Env} {x : BitVec 64} (hm : Match E Sy m) {r sz : Nat} (hb : E.regions[r]? = some (a, sz))
    (ho : 0 + 8 ≤ sz) (v : Sym) (hw : ∀ i < 8, findWrite r (0 + i) Sy.mem = some (v, i)) (hx : v.eval E = x) :
    WordAt m.dmem a 8 x.toNat := hx ▸ out_word0 hm hb ho v hw

/-- A literal's value. -/
theorem lit_nat {E : Env} {c : Nat} (h : c < 2 ^ 64) : ((Sym.lit c).eval E).toNat = c := by
  show (BitVec.ofNat 64 c).toNat = c
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem out_lit {E : Env} (hm : Match E Sy m) {r sz : Nat} (hb : E.regions[r]? = some (a, sz)) (ho : 0 + 8 ≤ sz)
    {c : Nat} (hc : c < 2 ^ 64) (hw : ∀ i < 8, findWrite r (0 + i) Sy.mem = some (.lit c, i)) :
    WordAt m.dmem a 8 c := by
  have := out_word0 hm hb ho (.lit c) hw
  rwa [lit_nat hc] at this

/-! ## Values -/

/-- The low two bits, as `movl; andl $3` gives them. -/
theorem and3 {E : Env} {x : Sym} :
    ((Sym.bin .and .W32 (.un .trunc .W32 x) (.lit 3)).eval E).toNat = (x.eval E).toNat % 4 := by
  show ((((((x.eval E).setWidth 32).setWidth 64).setWidth 32 &&& (BitVec.ofNat 64 3).setWidth 32).setWidth 64) :
    BitVec 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A jump table's target**, as `movslq; addq` computes it. -/
theorem tab_eval {E : Env} {t : Label} {w : BitVec 32} {r : Nat} {b : BitVec 64} (hb : E.base r = b)
    (hw : WordAt E.mem0 (b + BitVec.ofNat 64 o) 4 w.toNat) :
    (Sym.bin .add .W64 (.label t) (.un (.sext .W32) .W64 (.load r o 4))).eval E =
      (Kraken.label! t).toBitVec + w.signExtend 64 := by
  have h1 : (Sym.load r o 4).eval E = BitVec.ofNat 64 w.toNat := load_word (by rw [hb]) hw
  have h2 : (BitVec.ofNat 64 w.toNat).setWidth 32 = w := by
    apply BitVec.eq_of_toNat_eq
    have := w.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have h3 : (Sym.un (.sext .W32) .W64 (.load r o 4)).eval E = w.signExtend 64 := by
    show ((((Sym.load r o 4).eval E).setWidth 32).signExtend 64).setWidth 64 = _
    rw [h1, h2, BitVec.setWidth_eq]
  show BinOp.apply .add .W64 ((Sym.label t).eval E) ((Sym.un (.sext .W32) .W64 (.load r o 4)).eval E) = _
  rw [h3]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

omit [Kraken.Labels] in
/-- A byte as a word. -/
theorem word1 {d : DataMem} {x : BitVec 64} (hx : x.toNat < 256) (h : d.get? a = some (byteOf x 0)) :
    WordAt d a 1 x.toNat := wordAt_of_bytes (by simpa using hx) fun i hi ↦ by
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

/-- What is left of the test `testq %r15, %r15`. -/
theorem z15_t {E : Env}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval E = true) : E.regs .r15 = 0#64 :=
  and64.symm.trans (of_decide_eq_true (eq64.symm.trans h))

/-! ## `OS_FUNCTIONS` -/

/-- A word that a walk does not write. -/
theorem word_kept {E : Env} (hm : Match E Sy m) {r sz : Nat} {c : BitVec 64} (hb : E.regions[r]? = some (c, sz))
    (hle : o + n ≤ sz) (hw : ∀ i < n, findWrite r (o + i) Sy.mem = none)
    (hv : WordAt E.mem0 (c + BitVec.ofNat 64 o) n v) : WordAt m.dmem (c + BitVec.ofNat 64 o) n v :=
  hv.of_agree fun i hi ↦ by
    rw [addr_add, hm.mem r c sz hb (o + i) (by omega), memByte, hw i hi]

/-- **`OS_FUNCTIONS` holds std's table**: a walk stored it, or found it there. -/
theorem os_word {E : Env} (hm : Match E Sy m) {r : Nat} (hb : E.regions[r]? = some (osF, 8))
    (hmap : Mapped E.mem0 osF 8)
    (h : (∀ i < 8, findWrite r (0 + i) Sy.mem = some (.label hrkOsTable, i)) ∨
      ((∀ i < 8, findWrite r (0 + i) Sy.mem = none) ∧
        (SBool.not (.cmp .eq .W64 (.load r 0 8) (.label hrkOsTable))).eval E = false)) :
    WordAt m.dmem osF 8 osT.toNat := by
  have e0 : osF + BitVec.ofNat 64 0 = osF := BitVec.add_zero _
  rw [← e0]
  rcases h with h | ⟨h, hc⟩
  · exact word_written hm (v := .label hrkOsTable) hb (by decide) h (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  · refine word_kept hm hb (by decide) h ?_
    have h1 := wordAt_self hmap
    have h2 : E.load r 0 8 = BitVec.ofNat 64 (wordOf E.mem0 osF 8) :=
      load_word (by rw [Env.base_eq hb, e0]) h1
    have h3 : E.load r 0 8 = osT := of_eq (of_not_f hc)
    have h4 := wordOf_lt_pow E.mem0 osF 8
    rw [e0, ← h3, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h4 (by decide))]
    exact h1

/-! ## Calls of the C library -/

/-- The return of a call that std does not repeat. -/
theorem of_once (h : OncePost rt S σ G m m1) : ∃ σ', Eff rt S σ σ' G [] [] m m1 :=
  let ⟨⟨σ', h1, h2, h3, h4⟩, h5⟩ := h
  ⟨σ', Eff.of_same h1 h2 h3 h4 h5⟩

/-- An operating system's code, as the code packs it. -/
theorem os_code {E : Env} {a : Sym} :
    ((Sym.bin .or .W64 (.bin .shl .W64 a (.lit 32)) (.lit 2)).eval E).toNat % 4 = 2 := PerfCores.tag_code

end

section
variable [Host] {rt : Runtime} {S F : Nat} {σ0 σ : RtState} {take ws rs wins L R : List Blk} {m0 : MachineData}
  {vars : Nat → BitVec 64} {ret : BitVec 64} {code : List Directive} {k i : Nat} {jt : List (Nat × Nat)}
  {cuts : List Nat} {C : SState} {lv : List Leaf} {e : Option (BitVec 64)}

/-- **A walk from a state of the body** that may read `errno`. -/
theorem stepE (h : Fn rt S F σ0 take ws rs m0) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L st.data) (hw : Wins L wins)
    (he : ∀ a ∈ e, ErrCell σ0 take m0 wins st.data a) (hrun : run code jt cuts i C = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (env F ws wins (rs ++ exL e) m0 vars ret st.data) k) lv)
    (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match (env F ws wins (rs ++ exL e) m0 vars ret st.data) C st.data) (lim : List (Nat × Nat × Nat))
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (env F ws wins (rs ++ exL e) m0 vars ret st.data) k st' →
      Body rt σ0 take (Wr S ws m0) R m0 σ L st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (env F ws wins rs m0 vars ret st.data) lim) →
      Kept st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  walk_run hp hrun (env_wfE h hB hw he) (fun _ hlf ↦ mem_of_allOf hret hlf) hpc hm lim
    (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf)
    fun _ hlf st' hh hk hs ↦
      have hs' : SameOutside st.data.dmem st'.data.dmem (InLim (env F ws wins rs m0 vars ret st.data) lim) :=
        fun p hp ↦ hs p fun h' ↦ hp (inLim_of hl h')
      mem_of_allOf cont hlf st' hh (hB.write h.wrOk hk hs' fun _ hp ↦ lim_wr h hw hl hp) hs' hk

/-- **A walk of the function**, by its leaves: `out` its result, `win` the window, `e` the thread's `errno`, `j` the
directive its calls return to. -/
theorem walkI {tb : BitVec 64} {out : Option Blk} (h : IoOk rt S σ0 tb [] m0)
    (hf : Fn rt S F σ0 [] (wsF out) rsI m0) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hB : Body rt σ0 [] (Wr S (wsF out) m0) R m0 σ L st.data) (win : Option Blk) (hw : Wins L win.toList)
    (e : Option (BitVec 64)) (he : ∀ a ∈ e, ErrCell σ0 [] m0 win.toList st.data a) (a b : BitVec 64) (j : Nat)
    {regs : List (Reg64 × Sym)} {bounds : List (Sym × Nat)} {kn : List Write}
    (hrun : run code jt cuts i (stS F (out.toList.map (·.2)) (win.toList.map (·.2)) regs bounds kn e.isSome) = some lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (hr : AllOf (fun q ↦ st.data.regs.get64 q.1 =
      q.2.eval (EI F out win e m0 a b (Host.addrOf (k + j)).toBitVec st.data)) regs)
    (hb : AllOf (fun q ↦ (q.1.eval (EI F out win e m0 a b (Host.addrOf (k + j)).toBitVec st.data)).toNat < q.2) bounds)
    (hk : AllOf (fun w ↦ ∃ (c : BitVec 64) (x : BitVec 64),
      (EI F out win e m0 a b (Host.addrOf (k + j)).toBitVec st.data).base w.r = c ∧
      w.v.eval (EI F out win e m0 a b (Host.addrOf (k + j)).toBitVec st.data) = x ∧
        WordAt st.data.dmem (c + BitVec.ofNat 64 w.off) w.n x.toNat) kn)
    (lim : List (Nat × Nat × Nat)) (hl : LimIn ((frm F m0, F) :: (wsF out ++ win.toList)) lim)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (EI F out win e m0 a b (Host.addrOf (k + j)).toBitVec st.data) k st' →
      Body rt σ0 [] (Wr S (wsF out) m0) R m0 σ L st'.data →
      SameOutside st.data.dmem st'.data.dmem
        (InLim (EL F out win m0 a b (Host.addrOf (k + j)).toBitVec st.data) lim) →
      Kept st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  stepE hf hp hB hw he hrun (allOf_of_forall (retsTo_ok hj rfl)) hpc (img_match h hf hB rfl hr hb hk) lim hl hlim cont

/-- **`memcpy`'s call** of `n` bytes, which may be none where the destination is above the return address. -/
theorem memcpy_call {S0 n : Nat} (hcpy : MemcpySpec rt S0) {st : MachineState} (hpc : st.pc = Kraken.label! "memcpy")
    (hok : CallOk rt S0 σ [] st.data) (hn : (reg st.data .rdx).toNat = n)
    (hd : CallerBytes σ S0 st.data (reg st.data .rdi) n) (hs : CallerBytes σ S0 st.data (reg st.data .rsi) n)
    (hap : ∀ i < n, ¬ InRange (reg st.data .rdi) n (reg st.data .rsi + BitVec.ofNat 64 i))
    (h0 : 0 < n ∨ (rspOf st.data).toNat + 8 ≤ (reg st.data .rdi).toNat) (hga : GotApart (reg st.data .rdi) n) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Eff rt S0 σ σ (InRange (reg st.data .rdi) n) [] [] st.data st'.data) st := by
  subst hn
  have hst := hok.1.1.1
  refine (Spec.apply hcpy hpc ⟨?_, hst, .of_rt (by call_rule hok.1.2.1) hok.1.1 fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact (hd.2.2 i hi).1⟩).mono fun st2 ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1, h2, Eff.of_memcpy hok.1.1 h3 h4 hd hga⟩
  refine ⟨StackOk.mono hst (Nat.zero_le _), hd.1, hs.1, hd.2.1, hs.2.1, ?_, ?_⟩
  · by_cases hz : (reg st.data .rdx).toNat = 0
    · rw [hz]
      unfold Apart
      omega
    · exact Or.symm (apart_of_off (Nat.pos_of_ne_zero hz) (Nat.pos_of_ne_zero hz) hs.2.1 hd.2.1 hap)
  · rcases h0 with h0 | h0
    · refine Or.symm (apart_of_off (by decide) h0 hst.2.1 hd.2.1 fun i hi hin ↦ ?_)
      obtain ⟨j, hj, he⟩ := inRange_off hin
      refine (hd.2.2 j hj).2 (he ▸ ?_)
      rw [scratchRet_iff hst.1 hst.2.1, toNat_add_of_lt (by have := hst.2.1; omega)]
      omega
    · exact .inr h0

/-- **`free` in tail position**, of the function's last block: its return is the function's, and the words that the
function wrote of its caller's are left. -/
theorem free_tail {S0 n : Nat} {q : BitVec 64} (hfree : FreeSpec rt S0) (hf : Fn rt S F σ0 take ws rs m0)
    {st : MachineState} (hB : Body rt σ0 take (Wr S ws m0) R m0 σ [(q, n)] st.data) (hR : σ0.live.Perm (take ++ R))
    (hS : S0 ≤ S) (h1 : rspOf st.data = rspOf m0) (h2 : retOf st.data = retOf m0) (hd : st.data.df = false)
    (h3 : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r) (hpc : st.pc = Kraken.label! "free")
    (hdi : reg st.data .rdi = q) {G' : BitVec 64 → Prop} (hW : ∀ p, InBlks ws p → G' p) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      (∃ σ', Eff rt S σ0 σ' G' take [] m0 st'.data) ∧ ∀ (a : BitVec 64) (n v : Nat),
        (∀ i < n, InBlks ws (a + BitVec.ofNat 64 i)) → WordAt st.data.dmem a n v → WordAt st'.data.dmem a n v) st := by
  have hL : (q, n) ∈ [(q, n)] := List.mem_singleton_self _
  have hlive := hB.mem_live hL
  obtain ⟨g1, g2, g3, -⟩ := hB.at_.2.1.2.2 _ hlive
  have hr' : rspOf st.data = rspOf m0 - BitVec.ofNat 64 0 := h1.trans (BitVec.sub_zero _).symm
  refine (Spec.apply (hfree σ n) hpc ⟨⟨hB.rtPre (j := 0) hf.pre hf.take_off hr' (by omega), .inr (by
    rw [hdi]
    exact ⟨hlive, g1, g2, fun i hi ↦ ((hB.blk (j := 0) hf.pre hf.take_off hr' (by omega) hL).2.2 i hi).2⟩)⟩, (by call_rule hd)⟩).mono fun st2 ⟨k1, k2, k3, k4⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := Eff.of_free k3 (by rw [hdi]; exact g3) k4
  rw [hdi] at ef
  refine ⟨k1.trans h2, k2.trans (by rw [h1]), ⟨σ', Md.tail_eff hf hB h1 h3 hR hS ef (L' := []) (.refl _)
    (fun _ hp ↦ hp.elim) hW (.refl _)⟩, fun a n v ha hv ↦ hv.of_agree fun i hi ↦ ef.post.2.2.2.1 _ fun hp ↦ ?_⟩
  obtain ⟨j1, j2, j3⟩ := hf.ws_byte (ha i hi)
  rcases hp with hp | hp | (hp | hp) | hp
  · exact j2 (hB.own _ hp)
  · refine j3 (scratch_ret hf.pre.1 ?_)
    have h4 := hf.pre.1.1
    rw [scratch_iff (by rw [h1]; omega), h1] at hp
    rw [scratch_iff h4]
    omega
  · exact hp
  · exact j2 (hB.zone _ hp)
  · exact not_isNone_of_isSome (hB.kept _ j2 j1) hp

/-- **`__errno_location`'s call.** -/
theorem errno_call {S0 : Nat} {a : BitVec 64} (herr : ErrnoLocationSpec rt S0 a) {st : MachineState}
    (hpc : st.pc = Kraken.label! "__errno_location") (hpre : CallPre rt S0 σ st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Eff rt S0 σ σ NoG [] [] st.data st'.data ∧ reg st'.data .rax = a ∧ ErrnoOwned σ st'.data.dmem a) st :=
  (Spec.apply (herr σ) hpc hpre).mono fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦
    ⟨h1, h2, Eff.of_noEffect hpre.1 h3 h6, h4, h5⟩

end

end

end ProverAsm.Runtime.Topo.Stat
