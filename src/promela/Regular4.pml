#ifndef __ALGORITHMS_PML__
#define __ALGORITHMS_PML__
#  define ALGO_NAME      "ALGO_SYNTH_00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0"
#  define Algorithm(o,c) Alg_Synth(o,c)
#  define MAX_COLOR      (4)
#  define NUM_COLORS     (4)
inline Alg_Synth(obs, command)
{
command.move = STAY;
command.new_color = obs.color.me;
if
    :: (obs.color.me == BLACK) -> command.new_color = RED
    :: (obs.color.me == WHITE) ->
    if
        :: (obs.color.other == WHITE) -> command.new_color = BLACK; command.move = TO_HALF;
        :: (obs.color.other == RED) -> command.move = TO_OTHER
        :: else -> skip
    fi
    :: (obs.color.me == RED) ->
    if
        :: (obs.color.other == RED) -> command.new_color = YELLOW
        :: (obs.color.other == YELLOW) -> command.move = TO_OTHER
        :: else -> skip
    fi
    :: (obs.color.me == YELLOW) ->
    if
        :: (obs.color.other == YELLOW) -> command.new_color = WHITE
        :: (obs.color.other == WHITE) -> command.move = TO_OTHER
        :: else -> skip
    fi
    :: else -> command.new_color = WHITE
fi
}
#endif