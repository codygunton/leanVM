module

public import ProverX64V3Clmul.Whir.Project.Body.Setup2

/-!
# A call that owns its blocks, and the entry of the closure

- `Fx.own`: a call of one of the claim's functions that holds no block yet; the caller's blocks are among those that it does not use. `Eff.own`: what it did, for the caller.
- `Tk.enter`: the closure's first cut, from its arguments in the registers.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off)

/-- A call at `m` with a frame of `F` bytes, by a function that holds the blocks `new`; it writes the bytes `W` of the caller's frame. -/
@[expose] public def Fx.own (x : Fx) (new : List (BitVec 64 × Nat)) (m : MachineData) (F : Nat) (W : BitVec 64 → Prop) : Fx := ⟨x.c, new ++ x.old, m, x.S1 - x.F, F, W⟩

public section

variable [Kraken.Labels] {x : Fx} {m d' : MachineData} {F : Nat} {W : BitVec 64 → Prop} {new add : List (BitVec 64 × Nat)}

theorem Ok.own (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hF : F + x.F ≤ x.S1) (h16 : F % 16 = 0) (hW : ∀ q, W q → x.Bd q) : Ok (x.own new m F W) :=
  let h := hx.callSub hp hr hF h16 hW
  ⟨h.stk, h.room, h.al, h.fal, h.sub, h.wr, h.wrS, h.rd, h.rdMap⟩

theorem Hp.own (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hW : ∀ q, W q → x.Bd q) : Hp (x.own new m F W) [] m :=
  let h := Hp.callSub (F := F) hx hp hr hW
  ⟨h.df, h.stk, h.wr, fun _ _ _ _ ↦ rfl, by simp, List.Pairwise.nil⟩

/-- **What such a call did, for the caller**: its blocks `add` are new ones of the caller; of the caller's bytes it wrote at most `W` and the slot of its return address. -/
theorem Eff.own (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hW : ∀ q, W q → x.Bd q) (hq : Hp (x.own new m F W) add d')
    (hsv : ∀ r, calleeSaved r = true → d'.regs.get64 r = m.regs.get64 r) : Eff x new (add ++ new) m d' fun q ↦ InRange (rspOf m) 8 q ∨ W q := by
  have h1 := hx.rsp
  have h2 := hx.room
  have hS : x.S1 - x.F + x.F ≤ x.S1 := by omega
  have e1 : (rspOf m).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  have bd : ∀ {q}, x.Bd q → scratchRet x.m0 x.S1 q := fun hq ↦ (hx.scrR _).2 (by unfold Fx.Bd at hq; omega)
  have cs : ∀ {q}, scratchRet m (x.S1 - x.F) q → scratch m (x.S1 - x.F) q ∨ InRange (rspOf m) 8 q := fun {q} hq ↦ by
    unfold scratchRet at hq; unfold scratch
    rw [inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at hq ⊢
    rw [inRange_iff (by omega)]; omega
  have rl : ∀ {q}, AllocRd x.c.S x.c.R x.c.W x.c.mc x.old q → AllocRd x.c.S x.c.R x.c.W x.c.mc (new ++ x.old) q := fun h ↦
    h.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_append_right _ hb, h⟩)))
  have rb : ∀ {q}, (∃ c ∈ new, InRange c.1 c.2 q) → AllocRd x.c.S x.c.R x.c.W x.c.mc (new ++ x.old) q := fun ⟨c, hc, h⟩ ↦ .inr (.inr (.inr (.inr ⟨c, List.mem_append_left _ hc, h⟩)))
  have kp : ∀ {q}, AllocRd x.c.S x.c.R x.c.W x.c.mc (new ++ x.old) q → ¬ scratchRet m (x.S1 - x.F) q → ¬ W q → d'.dmem.get? q = m.dmem.get? q := fun h h3 h4 ↦ hq.kp _ h h3 h4
  have rs : ∀ {q}, scratchRet x.m0 x.S1 q → AllocRd x.c.S x.c.R x.c.W x.c.mc (new ++ x.old) q := fun h ↦ .inr (.inr (.inl (hx.sub _ h)))
  have rw : ∀ {q}, x.Wr q → AllocRd x.c.S x.c.R x.c.W x.c.mc (new ++ x.old) q := fun h ↦ (hx.wr _ h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  have nW : ∀ {q}, ¬ scratchRet x.m0 x.S1 q → ¬ W q := fun h h' ↦ h (bd (hW _ h'))
  have nS : ∀ {q}, ¬ scratchRet x.m0 x.S1 q → ¬ scratchRet m (x.S1 - x.F) q := fun h h' ↦ h ((hx.low hr hS).2 h')
  have nb : ∀ {q}, (∃ c ∈ new, InRange c.1 c.2 q) → ¬ scratchRet x.m0 x.S1 q := fun ⟨c, hc, h⟩ ↦ (hx.blk_off (hp.byte hc h).2).1
  have kb : ∀ {q}, (∃ c ∈ new, InRange c.1 c.2 q) → d'.dmem.get? q = m.dmem.get? q := fun h ↦ kp (rb h) (nS (nb h)) (nW (nb h))
  refine ⟨hsv, ⟨hq.df, fun q h ↦ ?_, fun q h ↦ ?_, fun q h h3 h4 ↦ (kp (rl h) (nS h3) (nW h3)).trans (hp.kp q h h3 h4), fun c hc ↦ ?_, ?_⟩, fun _ h ↦ List.mem_append_right _ h, fun q h hn ↦ ?_⟩
  · by_cases h3 : scratchRet m (x.S1 - x.F) q
    · exact hq.stk q h3
    · by_cases h4 : W q
      · exact hq.wr q h4
      · rw [kp (rs h) h3 h4]; exact hp.stk q h
  · rw [kp (rw h) (nS (hx.wrS q h)) (nW (hx.wrS q h))]; exact hp.wr q h
  · rcases List.mem_append.mp hc with hc | hc
    · have hb := hq.blk c hc
      exact ⟨hb.pos, hb.lt, hb.ne, hb.top, hb.map, fun q h h' ↦ hb.off q h (rl h')⟩
    · have hb := hp.blk c hc
      exact ⟨hb.pos, hb.lt, hb.ne, hb.top, fun i hi ↦ by rw [kb ⟨c, hc, inRange_lt hi⟩]; exact hb.map i hi, hb.off⟩
  · exact List.pairwise_append.mpr ⟨hq.sep, hp.sep, fun c hc c' hc' q h h' ↦ (hq.blk c hc).off q h (rb ⟨c', hc', h'⟩)⟩
  · have h3 : ¬ InRange (rspOf m) 8 q := fun h' ↦ hn (.inl h')
    have h4 : ¬ W q := fun h' ↦ hn (.inr h')
    rcases h with h | h | h | h
    · exact kp (rs (hx.fr h)) (fun h' ↦ (cs h').elim (fun h' ↦ ((hx.low hr hS).1 h').2 h) h3) h4
    · exact kp (h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))) (nS (hx.rd_off h).1) h4
    · exact kp (rw h) (nS (hx.wrS q h)) h4
    · exact kb h

end

end ProverX64V3Clmul.Whir.Project.Walk

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64}

theorem gh_enter : Gh y t o {} (g0 x (G y t o {})) := fun _ h1 _ ↦ ite_eq_right (by omega)

/-- **The closure's entry.** -/
theorem Tk.enter (T : Tk x k kf ka kd y t o) (hp : Hp x [] x.m0) (h1 : NativeRustcX64.reg x.m0 .rdi = o) (h2 : NativeRustcX64.reg x.m0 .rsi = y.f) (h3 : NativeRustcX64.reg x.m0 .rdx = BitVec.ofNat 64 t) :
    HAt x k c0 [] (fun g _ ↦ Gh y t o {} g) (g0 x (G y t o {})) ⟨x.m0, Host.addrOf k⟩ := by
  have hs : Walk.Shape { L0 with words := L0.words } [] [] [] c0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hR : Regs x c0 [] (g0 x (G y t o {})) := T.regs gh_enter hs hp (by simp) (by simp) List.Pairwise.nil
  refine .enter T.ok hp hR rfl rfl (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) (ali_ok gh_enter (al := []) (rest := []) rfl rfl (by simp)) gh_enter
  · rw [T.F]
    simp only [c0, Lay.cut, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h2)
    · exact .inr (.inr h1)
    · exact .inr (.inr h3)
    all_goals exact .inr (.inl rfl)
  · rw [T.F]
    rcases List.mem_cons.mp (show w ∈ ⟨0, 11984, 8, .var 16⟩ :: jobW from hw) with rfl | hw
    · exact .inl rfl
    · exact .inr (T.known gh_enter (rest := []) rfl w hw)
  · have b : ∀ {r : Nat} {q : Nat × Nat}, roL[r]? = some q → (c0.envAt k (g0 x (G y t o {})) x.m0).base (r + 1) = g0 x (G y t o {}) q.1 := fun h ↦ base_ro (rest := []) rfl h
    rcases List.mem_append.mp (show p ∈ [(gotLabel "malloc", 1), (gotLabel "memset", 2), (gotLabel "memcpy", 3)] ++ cstL.zipIdx.map fun c ↦ (c.1.1, 20 + c.2) from hp) with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      exacts [b (r := 0) rfl, b (r := 1) rfl, b (r := 2) rfl]
    · obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp hp
      have hi := List.mem_zipIdx_iff_getElem?.mp hc
      simp only at hi
      have hl : i < 13 := (List.getElem?_eq_some_iff.mp hi).1
      show (c0.envAt k _ x.m0).base (20 + i) = (Kraken.Labels.label! c.1).toBitVec
      rw [show 20 + i = 19 + i + 1 by omega, b (cst_get i hl).2, show g0 x (G y t o {}) (80 + i) = G y t o {} (80 + i) from gh_enter _ (by omega) (by omega)]
      have e : G y t o {} (80 + i) = cA i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [e, cA, List.getD_eq_getElem?_getD, hi]; rfl

end

end ProverX64V3Clmul.Whir.Project.Body
