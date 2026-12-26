module

public import ProverAsm.Runtime.X64.PoolInit.TurnTestWalks
public import ProverAsm.Runtime.X64.Spawn.Contract

/-!
# To the read of `RUST_MIN_STACK` (x86-64)

`to_getenv`: from directive `153`, where the first turn finds no least stack size kept, to the call of `getenv`'s closure
with the name `"RUST_MIN_STACK"` in the frame, or to `227` with the default `2 MiB`. The code first looks for a zero byte in
the name; both answers are followed. The answer "a zero byte" gives an error whose constant message has an address that is
`0` modulo `4`, so its drop runs no code (`and3_zero`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Spawn (getenv0Label)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- **At a directive of the turn**, before the new `Thread` exists: the turn's state, the thread's number in R13, the frame's
words `L`. -/
structure NameAt [Host] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat) (m : MachineData)
    (p wp : BitVec 64) (i : Nat) (σ1 : RtState) (tbs : Nat → BitVec 64) (Bs R : List Topo.Blk) (L : List (Nat × Nat))
    (d : MachineData) : Prop where
  turn : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d
  vals : StdVals tb d.dmem
  words : FrameWords m d L
  r13 : reg d .r13 = BitVec.ofNat 64 i

end

public section

/-- The low two bits of an address that is `0` modulo `4`, as the code takes them. -/
theorem and3_zero {x : BitVec 64} (h : x.toNat % 4 = 0) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 3) = 0 := by
  show (((x.setWidth 32).setWidth 64).setWidth 32 &&& (BitVec.ofNat 64 3).setWidth 32).setWidth 64 = 0
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 3).toNat % 2 ^ 32 = 2 ^ 2 - 1 := by decide
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  show _ = 0
  omega

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk} {L : List (Nat × Nat)}

/-- **From `153` to the read of `RUST_MIN_STACK`**, or to `227` with the default stack size. -/
theorem to_getenv (hp : Placed code k) (hdk : DfKept) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hmask : ReadOnly Sc σ c P tb m (addrOf nulMask, 16)) (hal : (addrOf nulErrorLabel).toNat % 4 = 0)
    (hL : ∀ x ∈ L, x.1 ∈ nameOs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 153))
    (hr : rspOf st.data = fb m + 8#64) (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248)
    (a : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L st'.data ∧
      ((st'.pc = Host.addrOf (k + 227) ∧ rspOf st'.data = fb m + 8#64 ∧
          reg st'.data .r8 = BitVec.ofNat 64 2097152) ∨
        (st'.pc = Kraken.label! getenv0Label ∧ retOf st'.data = Host.addrOf (k + 189) ∧ rspOf st'.data = fb m ∧
          reg st'.data .rdi = fb m + BitVec.ofNat 64 56 ∧ reg st'.data .rsi = fb m + BitVec.ofNat 64 248 ∧
          WordAt st'.data.dmem (fb m + BitVec.ofNat 64 262) 1 0))) st := by
  have hL' : ∀ x ∈ L, x.1 ∈ nameOs ∧ x.1 + 8 ≤ 744 := fun x hx ↦ ⟨hL x hx, by
    have : ∀ o ∈ nameOs, o + 8 ≤ 744 := by decide
    exact this _ (hL x hx)⟩
  have hnil : ∀ b ∈ ([] : List Topo.Blk), (b ∈ Bs ∨ b ∈ stdStatics tb) ∧ 0 < b.2 := nofun
  -- the frame's environment and state at `d`
  let envD : MachineData → Env := fun d ↦ Env.ofMachine d [(fb m, 744)] (fun _ ↦ 0) (Host.addrOf (k + 189)).toBitVec
  have start : ∀ {d : MachineData}, rspOf d = fb m + 8#64 → reg d .r14 = fb m + BitVec.ofNat 64 248 →
      Match (envD d) nameS d := fun h1 h2 ↦
    match_ofMachine ⟨rfl, trivial⟩ ⟨h1.trans (rsp8 rfl).symm, h2, trivial⟩ trivial trivial trivial
  refine Eventually.bind (turn_walk hp hdk h hs hpc a.turn a.vals wZ1 (env := envD st.data) (Us := []) (Rs := []) rfl rfl
    (fun r _ h ↦ h) hnil .nil nofun (fun _ _ ↦ not_inBlks_nil) (start hr h14) (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; trivial) rfl wZ1_ok hL' a.words) fun st1 ⟨lf, hlf, hh, hi1, hv1, hw1, _⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hrsp, hr14, hr13⟩ := wZ1_regs
  have hm1 : Match (envD st.data) wZ1.S0 st1.data := hh.1
  have hsp1 : rspOf st1.data = fb m + 8#64 := (hm1.regs _ _ hrsp).trans (rsp8 rfl)
  have hkey : WordAt st1.data.dmem (fb m + BitVec.ofNat 64 262) 1 0 :=
    wordAt_leaf hm1 (r := 0) (o := 262) (w := 1) (x := 0) (v := .lit 0) rfl (by decide) (by decide) (by decide) rfl wZ1_key
  -- the test
  refine Eventually.bind (zero_test (A := fb m) hp hdk hh.2.2 hsp1 (fb_mapped h.rtp hi1.fr.1) (fb_noWrap h.rtp)
    fun j hj ↦ hi1.fr.1 _ (hmask.2.2.1 j hj)) fun st2 ⟨hpc2, hq⟩ ↦ ?_
  have hsp2 : rspOf st2.data = fb m + 8#64 := (hq.regs .rsp nofun nofun).trans hsp1
  have h142 : reg st2.data .r14 = fb m + BitVec.ofNat 64 248 :=
    (hq.regs .r14 nofun nofun).trans (hm1.regs _ _ hr14)
  have h132 : reg st2.data .r13 = BitVec.ofNat 64 i :=
    (hq.regs .r13 nofun nofun).trans ((hm1.regs _ _ hr13).trans a.r13)
  have hkey2 : WordAt st2.data.dmem (fb m + BitVec.ofNat 64 262) 1 0 := hkey.of_agree fun _ _ ↦ hq.mem _
  refine Eventually.bind (turn_walk hp hdk h hs hpc2 (hi1.quiet h hs hq) (hv1.quiet hq) wZ2 (env := envD st2.data)
    (Us := []) (Rs := []) rfl rfl (fun r _ h ↦ h) hnil .nil nofun (fun _ _ ↦ not_inBlks_nil) (start hsp2 h142) (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl | rfl | rfl <;> first | trivial | rfl) rfl wZ2_ok hL' (hw1.quiet hq))
    fun st3 ⟨lf, hlf, hh, hi3, hv3, hw3, _⟩ ↦ ?_
  -- the answer "a zero byte"
  have none : st3.pc = Host.addrOf (k + 213) → rspOf st3.data = fb m + 8#64 → reg st3.data .r13 = BitVec.ofNat 64 i →
      Eventually (step1 Host.exe) (fun st' ↦ NameAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L st'.data ∧
        st'.pc = Host.addrOf (k + 227) ∧ rspOf st'.data = fb m + 8#64 ∧
        reg st'.data .r8 = BitVec.ofNat 64 2097152) st3 := fun hpc3 hsp3 h133 ↦ by
    let env : Env := Env.ofMachine st3.data [(fb m, 744)] (fun _ ↦ 0) (Host.addrOf (k + 189)).toBitVec
    have hm3 : Match env errS st3.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp3.trans (rsp8 rfl).symm, trivial⟩ trivial trivial trivial
    refine (turn_walk hp hdk h hs hpc3 hi3 hv3 wZ3 (env := env) (Us := []) (Rs := []) rfl rfl (fun r _ h ↦ h) hnil .nil
      nofun (fun _ _ ↦ not_inBlks_nil) hm3 (by
        intro lf hlf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl | rfl <;> first | trivial | rfl) rfl wZ3_ok hL' hw3).mono
      fun st4 ⟨lf, hlf, hh, hi4, hv4, hw4, _⟩ ↦ ?_
    obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6⟩ := wZ3_regs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl
    · exact ⟨⟨hi4, hv4, hw4, (hh.1.regs _ _ g2).trans h133⟩, hh.2.2, (hh.1.regs _ _ g1).trans (rsp8 rfl),
        hh.1.regs _ _ g3⟩
    · exact ⟨⟨hi4, hv4, hw4, (hh.1.regs _ _ g5).trans h133⟩, hh.2.2, (hh.1.regs _ _ g4).trans (rsp8 rfl),
        hh.1.regs _ _ g6⟩
    · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
          (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (addrOf nulErrorLabel)) (BitVec.ofNat 64 3))
          (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (addrOf nulErrorLabel)) (BitVec.ofNat 64 3)))
          (BitVec.ofNat 64 0) = false := hh.2.1.1
      rw [and3_zero hal] at hc
      exact absurd hc (by decide)
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5, g6⟩ := wZ2_regs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · exact (none hh.2.2 ((hh.1.regs _ _ g1).trans (rsp8 rfl)) ((hh.1.regs _ _ g2).trans h132)).mono
      fun _ h' ↦ ⟨h'.1, .inl h'.2⟩
  · exact (none hh.2.2 ((hh.1.regs _ _ g3).trans (rsp8 rfl)) ((hh.1.regs _ _ g4).trans h132)).mono
      fun _ h' ↦ ⟨h'.1, .inl h'.2⟩
  · exact (none hh.2.2 ((hh.1.regs _ _ g5).trans (rsp8 rfl)) ((hh.1.regs _ _ g6).trans h132)).mono
      fun _ h' ↦ ⟨h'.1, .inl h'.2⟩
  · obtain ⟨c1, c2, c3, -, c5⟩ := wZ2_call
    have hm3 : Match (envD st2.data) wZ2.S3 st3.data := hh.1
    exact .done _ ⟨⟨hi3, hv3, hw3, (hm3.regs _ _ c5).trans h132⟩, .inr ⟨hh.2.2.1, hh.2.2.2,
      (hm3.regs _ _ c1).trans (ptr0_eval _ 0), hm3.regs _ _ c2, hm3.regs _ _ c3,
      word_kept hm3 (r := 0) (o := 262) (n := 744) rfl (by decide) wZ2_key hkey2⟩⟩

end

#guard_axioms to_getenv

end ProverAsm.Runtime.X64.PoolInit
